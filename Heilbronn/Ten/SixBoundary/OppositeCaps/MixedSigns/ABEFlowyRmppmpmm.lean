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

/-! The scalar contradiction of the AB/EF route Rmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb20 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: tb14
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (874203/1000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨134, false, (437547312073/500000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨14, false, (3761/5000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (740557431/3437500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (226218831/1000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨34, true, (35399718713/125000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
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
    cap_seed hs (3,4,1) true (437547312073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((437547312073/500000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (740557431/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-740557431/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (226218831/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-226218831/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (47445780491/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-47445780491/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(1,[247, 179]), (-1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 1 3 4 5 7
def clause : Clause := [[(1,[345, 17]), (-1,[457, 13]), (-1,[357, 14]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 3 4 1 7 9
def clause : Clause := [[(-1,[147, 239]), (-1,[179, 234]), (-1,[479, 123]), (1,[149, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (1,[179, 246]), (-1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [[(-1,[128, 479]), (1,[189, 247]), (-1,[289, 147]), (-1,[129, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 3 4 5 7
def clause : Clause := [[(1,[345, 679]), (-1,[457, 369]), (-1,[357, 469]), (-1,[347, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(1,[246, 569]), (-1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(1,[247, 178]), (-1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 2 5 1 8
def clause : Clause := [[(-1,[125, 478]), (1,[158, 247]), (-1,[128, 457]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (-1,[357, 49]), (1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (1,[157, 249]), (-1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [[(-1,[248, 569]), (-1,[489, 256]), (-1,[289, 456]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 56, 36], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 1, [7, 42, 37], ⟨347, false, (376143/1000000)⟩⟩, ⟨.polynomial 2, [2, 35, 30], ⟨179, false, (42641/125000)⟩⟩, ⟨.polynomial 3, [81, 68, 79, 71, 21], ⟨56, true, (11443/100000)⟩⟩, ⟨.polynomial 4, [88, 55, 87, 62, 14], ⟨29, true, (103313/1000000)⟩⟩, ⟨.polynomial 5, [85, 63, 0, 64, 29], ⟨289, true, (147271/500000)⟩⟩, ⟨.polynomial 6, [68, 64, 67, 65, 13], ⟨234, true, (51627/500000)⟩⟩, ⟨.polynomial 7, [85, 51, 81, 53, 28], ⟨358, true, (29371/200000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (29371/200000)⟩, ⟨234, true, (51627/500000)⟩, ⟨289, true, (147271/500000)⟩, ⟨29, true, (103313/1000000)⟩, ⟨56, true, (11443/100000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨247, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 48, 84, 53, 27], ⟨346, true, (50991/500000)⟩⟩, ⟨.polynomial 9, [83, 52, 82, 53, 30], ⟨389, true, (15621/125000)⟩⟩, ⟨.polynomial 10, [3, 52, 74, 56, 15], ⟨235, true, (140591/1000000)⟩⟩, ⟨.polynomial 11, [90, 40, 81, 55, 9], ⟨48, true, (93013/1000000)⟩⟩, ⟨.polynomial 12, [5, 46, 70, 58, 23], ⟨349, true, (147267/500000)⟩⟩, ⟨.polynomial 13, [72, 47, 71, 48, 24], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 14, [74, 42, 72, 47, 14], ⟨247, true, (25711/125000)⟩⟩, ⟨.polynomial 15, [60, 44, 59, 48, 13], ⟨148, true, (6563/50000)⟩⟩]
def state1 : List Endpoint := [⟨148, true, (6563/50000)⟩, ⟨247, true, (25711/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨349, true, (147267/500000)⟩, ⟨48, true, (93013/1000000)⟩, ⟨235, true, (140591/1000000)⟩, ⟨389, true, (15621/125000)⟩, ⟨346, true, (50991/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 44, 3, 49, 16], ⟨347, true, (129219/1000000)⟩⟩, ⟨.polynomial 17, [95, 53, 89, 58, 23], ⟨57, true, (2493/20000)⟩⟩, ⟨.polynomial 18, [7, 52, 73, 64, 29], ⟨359, true, (65881/500000)⟩⟩, ⟨.polynomial 19, [61, 55, 60, 57, 25], ⟨157, true, (59281/500000)⟩⟩, ⟨.polynomial 20, [97, 52, 86, 65, 22], ⟨14, true, (21479/125000)⟩⟩, ⟨.polynomial 20, [98, 53, 87, 66, 36], ⟨139, true, (157623/1000000)⟩⟩, ⟨.polynomial 21, [99, 48, 88, 64, 24], ⟨15, true, (6037/62500)⟩⟩, ⟨.polynomial 22, [76, 51, 70, 56, 22], ⟨179, true, (25741/250000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (25741/250000)⟩, ⟨15, true, (6037/62500)⟩, ⟨139, true, (157623/1000000)⟩, ⟨14, true, (21479/125000)⟩, ⟨157, true, (59281/500000)⟩, ⟨359, true, (65881/500000)⟩, ⟨57, true, (2493/20000)⟩, ⟨347, true, (129219/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [19, 56, 90, 82, 38], ⟨129, true, (11129/100000)⟩⟩, ⟨.polynomial 24, [61, 102, 66, 4, 8, 2, 31], ⟨17, true, (24197/250000)⟩⟩, ⟨.polynomial 25, [58, 108, 1, 97, 84, 93, 36], ⟨69, true, (11513/100000)⟩⟩, ⟨.polynomial 26, [86, 0, 13, 109, 85, 92, 34], ⟨46, true, (97121/1000000)⟩⟩, ⟨.polynomial 27, [61, 89, 4, 21, 56, 92, 28], ⟨237, true, (23723/200000)⟩⟩, ⟨.polynomial 28, [62, 77, 57, 83, 61, 79, 26], ⟨246, true, (12677/100000)⟩⟩, ⟨.polynomial 29, [63, 22, 59, 72, 14, 71, 36], ⟨178, true, (7401/62500)⟩⟩, ⟨.polynomial 30, [64, 12, 59, 73, 63, 72, 37], ⟨179, true, (140361/1000000)⟩⟩]
def state3 : List Endpoint := [⟨179, true, (140361/1000000)⟩, ⟨178, true, (7401/62500)⟩, ⟨246, true, (12677/100000)⟩, ⟨237, true, (23723/200000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨69, true, (11513/100000)⟩, ⟨17, true, (24197/250000)⟩, ⟨129, true, (11129/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [89, 10, 80, 74, 87, 72, 45], ⟨569, true, (1932/15625)⟩⟩, ⟨.polynomial 32, [65, 96, 8, 24, 91, 73, 43], ⟨369, true, (116271/1000000)⟩⟩, ⟨.polynomial 33, [68, 5, 89, 17, 92, 75, 45], ⟨379, true, (6471/40000)⟩⟩, ⟨.polynomial 34, [113, 68, 12, 18, 112, 71, 38], ⟨47, true, (2951/31250)⟩⟩, ⟨.polynomial 35, [88, 64, 30, 69, 11, 65, 35], ⟨189, true, (126367/1000000)⟩⟩, ⟨.polynomial 36, [96, 33, 25, 94, 117, 74, 61], ⟨568, true, (35193/250000)⟩⟩, ⟨.polynomial 37, [31, 63, 96, 79, 99, 74, 42], ⟨257, true, (60643/500000)⟩⟩, ⟨.polynomial 38, [97, 104, 108, 88, 34, 70, 63], ⟨689, true, (36267/250000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (36267/250000)⟩, ⟨257, true, (60643/500000)⟩, ⟨568, true, (35193/250000)⟩, ⟨189, true, (126367/1000000)⟩, ⟨47, true, (2951/31250)⟩, ⟨379, true, (6471/40000)⟩, ⟨369, true, (116271/1000000)⟩, ⟨569, true, (1932/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨689, true, (36267/250000)⟩, ⟨257, true, (60643/500000)⟩, ⟨568, true, (35193/250000)⟩, ⟨189, true, (126367/1000000)⟩, ⟨47, true, (2951/31250)⟩, ⟨379, true, (6471/40000)⟩, ⟨369, true, (116271/1000000)⟩, ⟨569, true, (1932/15625)⟩, ⟨179, true, (140361/1000000)⟩, ⟨178, true, (7401/62500)⟩, ⟨246, true, (12677/100000)⟩, ⟨237, true, (23723/200000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨69, true, (11513/100000)⟩, ⟨17, true, (24197/250000)⟩, ⟨129, true, (11129/100000)⟩, ⟨15, true, (6037/62500)⟩, ⟨139, true, (157623/1000000)⟩, ⟨14, true, (21479/125000)⟩, ⟨157, true, (59281/500000)⟩, ⟨57, true, (2493/20000)⟩, ⟨347, true, (129219/1000000)⟩, ⟨148, true, (6563/50000)⟩, ⟨247, true, (25711/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨48, true, (93013/1000000)⟩, ⟨389, true, (15621/125000)⟩, ⟨234, true, (51627/500000)⟩, ⟨56, true, (11443/100000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (740557431/3437500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 30, 33, 36, 37, 38, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 79, 80, 81, 82, 84, 85, 88, 89, 90, 93, 94, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 114, 115, 116, 117, 118, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [66, 81, 16, 63, 87, 2, 48], ⟨168, true, (101761/1000000)⟩⟩, ⟨.polynomial 40, [63, 7, 66, 59, 22, 8, 36], ⟨679, true, (18763/200000)⟩⟩, ⟨.polynomial 41, [88, 15, 8], ⟨39, true, (324401/1000000)⟩⟩, ⟨.polynomial 42, [7, 23, 65], ⟨45, true, (156041/500000)⟩⟩, ⟨.polynomial 43, [83, 73, 10], ⟨239, true, (302271/1000000)⟩⟩, ⟨.polynomial 44, [28, 6, 67], ⟨245, true, (209987/500000)⟩⟩, ⟨.polynomial 45, [29, 44, 62], ⟨279, false, (7221/12500)⟩⟩, ⟨.polynomial 46, [81, 76, 14], ⟨259, true, (19353/62500)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (19353/62500)⟩, ⟨279, false, (7221/12500)⟩, ⟨245, true, (209987/500000)⟩, ⟨239, true, (302271/1000000)⟩, ⟨45, true, (156041/500000)⟩, ⟨39, true, (324401/1000000)⟩, ⟨679, true, (18763/200000)⟩, ⟨168, true, (101761/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [81, 78, 7], ⟨128, true, (287761/1000000)⟩⟩, ⟨.polynomial 48, [80, 78, 7], ⟨279, true, (55963/200000)⟩⟩, ⟨.polynomial 49, [80, 79, 10], ⟨289, true, (82767/250000)⟩⟩, ⟨.polynomial 50, [32, 76, 73], ⟨345, true, (315219/1000000)⟩⟩, ⟨.polynomial 51, [33, 17, 68], ⟨349, true, (191997/500000)⟩⟩, ⟨.polynomial 52, [75, 72, 32], ⟨145, true, (152281/500000)⟩⟩, ⟨.polynomial 53, [73, 70, 22], ⟨149, true, (326361/1000000)⟩⟩, ⟨.polynomial 54, [104, 8], ⟨29, true, (2429/20000)⟩⟩]
def state6 : List Endpoint := [⟨29, true, (2429/20000)⟩, ⟨149, true, (326361/1000000)⟩, ⟨145, true, (152281/500000)⟩, ⟨349, true, (191997/500000)⟩, ⟨345, true, (315219/1000000)⟩, ⟨289, true, (82767/250000)⟩, ⟨279, true, (55963/200000)⟩, ⟨128, true, (287761/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [2], ⟨134, false, (347719/500000)⟩⟩, ⟨.polynomial 56, [5], ⟨135, false, (684781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 28, 30, 108, 102, 96, 85], ⟨368, true, (31793/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [70, 93, 47, 109, 104, 30, 84], ⟨367, true, (122317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [70, 90, 101, 110, 34, 92, 29], ⟨167, true, (131009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 85, 104, 107, 46, 88, 43], ⟨468, true, (24603/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [64, 86, 95, 101, 16, 10, 8], ⟨456, true, (322391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [65, 87, 96, 102, 46, 44, 82], ⟨467, true, (114059/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (114059/1000000)⟩, ⟨456, true, (322391/1000000)⟩, ⟨468, true, (24603/250000)⟩, ⟨167, true, (131009/1000000)⟩, ⟨367, true, (122317/1000000)⟩, ⟨368, true, (31793/250000)⟩, ⟨135, false, (684781/1000000)⟩, ⟨134, false, (347719/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 88, 97, 103, 99, 11, 9], ⟨469, true, (193253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 89, 98, 104, 15, 30, 33], ⟨679, true, (20389/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 90, 99, 105, 15, 52, 29], ⟨689, true, (77157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 33, 96, 106, 118, 114, 109], ⟨16, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [66, 3, 97, 38, 66], ⟨246, false, (198431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [67, 4, 98, 39, 21, 89], ⟨569, true, (146433/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [67, 0, 99, 104, 57, 18, 17], ⟨346, true, (82151/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [24, 5, 100, 102, 54, 106], ⟨246, true, (144839/1000000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (144839/1000000)⟩, ⟨346, true, (82151/500000)⟩, ⟨569, true, (146433/1000000)⟩, ⟨246, false, (198431/500000)⟩, ⟨16, true, (58023/500000)⟩, ⟨689, true, (77157/500000)⟩, ⟨679, true, (20389/125000)⟩, ⟨469, true, (193253/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [67, 94, 97, 53, 120, 28], ⟨57, true, (130123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [68, 95, 98, 54, 120, 51, 49], ⟨17, true, (8701/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [69, 96, 99, 55, 113, 2, 108], ⟨267, true, (12697/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [70, 97, 100, 56, 30, 110, 27], ⟨279, true, (368773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [71, 98, 101, 57, 102, 22], ⟨157, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [72, 99, 102, 58, 54, 22, 91], ⟨179, true, (71149/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 0, 94, 97, 50, 10, 51], ⟨67, true, (103637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [70, 1, 95, 98, 66, 119, 34], ⟨237, true, (42343/250000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (42343/250000)⟩, ⟨67, true, (103637/1000000)⟩, ⟨179, true, (71149/500000)⟩, ⟨157, true, (122791/1000000)⟩, ⟨279, true, (368773/1000000)⟩, ⟨267, true, (12697/125000)⟩, ⟨17, true, (8701/62500)⟩, ⟨57, true, (130123/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (42343/250000)⟩, ⟨67, true, (103637/1000000)⟩, ⟨179, true, (71149/500000)⟩, ⟨157, true, (122791/1000000)⟩, ⟨279, true, (368773/1000000)⟩, ⟨267, true, (12697/125000)⟩, ⟨17, true, (8701/62500)⟩, ⟨57, true, (130123/1000000)⟩, ⟨346, true, (82151/500000)⟩, ⟨569, true, (146433/1000000)⟩, ⟨246, false, (198431/500000)⟩, ⟨16, true, (58023/500000)⟩, ⟨689, true, (77157/500000)⟩, ⟨469, true, (193253/500000)⟩, ⟨467, true, (114059/1000000)⟩, ⟨456, true, (322391/1000000)⟩, ⟨468, true, (24603/250000)⟩, ⟨167, true, (131009/1000000)⟩, ⟨367, true, (122317/1000000)⟩, ⟨368, true, (31793/250000)⟩, ⟨135, false, (684781/1000000)⟩, ⟨134, false, (347719/500000)⟩, ⟨29, true, (2429/20000)⟩, ⟨349, true, (191997/500000)⟩, ⟨289, true, (82767/250000)⟩, ⟨128, true, (287761/1000000)⟩, ⟨239, true, (302271/1000000)⟩, ⟨39, true, (324401/1000000)⟩, ⟨47, true, (2951/31250)⟩, ⟨379, true, (6471/40000)⟩, ⟨46, true, (97121/1000000)⟩, ⟨129, true, (11129/100000)⟩, ⟨148, true, (6563/50000)⟩, ⟨247, true, (25711/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (740557431/3437500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 31, 35, 37, 44, 45, 52, 55, 62, 63, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 126, 128, 130, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [37, 2, 62, 64, 77, 25, 24], ⟨278, true, (169363/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [38, 3, 63, 65, 45, 32], ⟨279, false, (273751/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [39, 4, 64, 66, 74, 25], ⟨347, true, (145003/1000000)⟩⟩, ⟨.polynomial 57, [8, 17], ⟨249, true, (144497/200000)⟩⟩, ⟨.polynomial 58, [90, 5, 9], ⟨27, true, (298213/1000000)⟩⟩, ⟨.polynomial 59, [89, 35, 13], ⟨34, true, (354423/1000000)⟩⟩, ⟨.polynomial 60, [90, 17, 74], ⟨13, true, (151023/500000)⟩⟩, ⟨.polynomial 61, [91, 8, 25], ⟨37, true, (159477/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (159477/500000)⟩, ⟨13, true, (151023/500000)⟩, ⟨34, true, (354423/1000000)⟩, ⟨27, true, (298213/1000000)⟩, ⟨249, true, (144497/200000)⟩, ⟨347, true, (145003/1000000)⟩, ⟨279, false, (273751/500000)⟩, ⟨278, true, (169363/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [92, 90, 27], ⟨38, true, (78293/250000)⟩⟩, ⟨.polynomial 63, [37, 16, 76], ⟨45, true, (63511/200000)⟩⟩, ⟨.polynomial 64, [54, 14, 72], ⟨247, false, (82919/200000)⟩⟩, ⟨.polynomial 65, [87, 84, 20], ⟨259, true, (332433/1000000)⟩⟩, ⟨.polynomial 66, [87, 17, 29], ⟨127, true, (65117/200000)⟩⟩, ⟨.polynomial 67, [87, 86, 25], ⟨289, true, (170157/500000)⟩⟩, ⟨.polynomial 1, [11, 83, 81], ⟨345, true, (331003/1000000)⟩⟩, ⟨.polynomial 68, [12, 44, 77], ⟨349, true, (199889/500000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (199889/500000)⟩, ⟨345, true, (331003/1000000)⟩, ⟨289, true, (170157/500000)⟩, ⟨127, true, (65117/200000)⟩, ⟨259, true, (332433/1000000)⟩, ⟨247, false, (82919/200000)⟩, ⟨45, true, (63511/200000)⟩, ⟨38, true, (78293/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [83, 80, 19], ⟨145, true, (308791/1000000)⟩⟩, ⟨.polynomial 2, [81, 79, 19], ⟨149, true, (164149/500000)⟩⟩, ⟨.polynomial 6, [97, 14, 44, 95, 60], ⟨234, true, (54373/500000)⟩⟩, ⟨.polynomial 70, [52, 92, 15, 24, 17], ⟨246, true, (84489/500000)⟩⟩, ⟨.polynomial 7, [105, 91, 11, 5, 75], ⟨358, true, (22243/125000)⟩⟩, ⟨.polynomial 9, [12, 5, 48, 92, 76], ⟨389, true, (7483/40000)⟩⟩, ⟨.polynomial 71, [15, 1, 13, 92, 76], ⟨138, true, (109133/500000)⟩⟩, ⟨.polynomial 72, [17, 89, 13, 94, 64], ⟨48, true, (111171/1000000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (111171/1000000)⟩, ⟨138, true, (109133/500000)⟩, ⟨389, true, (7483/40000)⟩, ⟨358, true, (22243/125000)⟩, ⟨246, true, (84489/500000)⟩, ⟨234, true, (54373/500000)⟩, ⟨149, true, (164149/500000)⟩, ⟨145, true, (308791/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [5, 58, 20, 95, 64], ⟨248, true, (23849/250000)⟩⟩, ⟨.polynomial 13, [0, 90, 21, 91, 71], ⟨489, true, (27559/250000)⟩⟩, ⟨.polynomial 14, [104, 88, 22, 90, 63], ⟨247, true, (105357/500000)⟩⟩, ⟨.polynomial 16, [99, 89, 11, 91, 64], ⟨347, true, (147787/1000000)⟩⟩, ⟨.polynomial 19, [98, 95, 97, 11, 69], ⟨157, true, (123491/1000000)⟩⟩, ⟨.polynomial 20, [22, 11, 112, 101, 68], ⟨14, true, (202731/1000000)⟩⟩, ⟨.polynomial 21, [23, 90, 113, 100, 69], ⟨15, true, (99699/1000000)⟩⟩, ⟨.polynomial 74, [107, 44, 104, 46, 41], ⟨569, true, (166121/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (166121/1000000)⟩, ⟨15, true, (99699/1000000)⟩, ⟨14, true, (202731/1000000)⟩, ⟨157, true, (123491/1000000)⟩, ⟨347, true, (147787/1000000)⟩, ⟨247, true, (105357/500000)⟩, ⟨489, true, (27559/250000)⟩, ⟨248, true, (23849/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [54, 14, 115, 28, 81], ⟨129, true, (1994/15625)⟩⟩, ⟨.polynomial 25, [15, 119, 0, 63, 29, 44, 78], ⟨69, true, (144733/1000000)⟩⟩, ⟨.polynomial 26, [9, 0, 8, 120, 30, 116, 76], ⟨46, true, (52061/500000)⟩⟩, ⟨.polynomial 75, [20, 46, 18, 119, 105, 0, 56], ⟨56, true, (81027/500000)⟩⟩, ⟨.polynomial 76, [21, 109, 101, 116, 20, 112, 46], ⟨359, true, (193043/1000000)⟩⟩, ⟨.polynomial 29, [101, 16, 100, 107, 69, 106, 78], ⟨178, true, (123559/1000000)⟩⟩, ⟨.polynomial 30, [102, 1, 100, 108, 20, 107, 79], ⟨179, true, (31731/200000)⟩⟩, ⟨.polynomial 77, [54, 16, 55, 109, 105, 107, 60], ⟨568, true, (175553/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (175553/1000000)⟩, ⟨179, true, (31731/200000)⟩, ⟨178, true, (123559/1000000)⟩, ⟨359, true, (193043/1000000)⟩, ⟨56, true, (81027/500000)⟩, ⟨46, true, (52061/500000)⟩, ⟨69, true, (144733/1000000)⟩, ⟨129, true, (1994/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [22, 120, 7, 48, 36, 108, 85], ⟨369, true, (16939/125000)⟩⟩, ⟨.polynomial 33, [106, 41, 29, 13, 37, 110, 87], ⟨379, true, (11963/62500)⟩⟩, ⟨.polynomial 78, [127, 74, 21, 12, 33, 25, 63], ⟨58, true, (1753/6250)⟩⟩, ⟨.polynomial 34, [128, 107, 12, 15, 36, 110, 63], ⟨47, true, (126973/1000000)⟩⟩, ⟨.polynomial 35, [69, 106, 30, 108, 11, 107, 33], ⟨189, true, (169513/1000000)⟩⟩, ⟨.polynomial 37, [26, 104, 41, 114, 71, 112, 85], ⟨257, true, (127737/1000000)⟩⟩, ⟨.polynomial 39, [116, 128, 15, 65, 39, 6, 100], ⟨168, true, (121717/1000000)⟩⟩, ⟨.polynomial 79, [118, 13, 23, 6, 38, 60, 102], ⟨689, true, (180091/1000000)⟩⟩]
def state15 : List Endpoint := [⟨689, true, (180091/1000000)⟩, ⟨168, true, (121717/1000000)⟩, ⟨257, true, (127737/1000000)⟩, ⟨189, true, (169513/1000000)⟩, ⟨47, true, (126973/1000000)⟩, ⟨58, true, (1753/6250)⟩, ⟨379, true, (11963/62500)⟩, ⟨369, true, (16939/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨689, true, (180091/1000000)⟩, ⟨168, true, (121717/1000000)⟩, ⟨257, true, (127737/1000000)⟩, ⟨189, true, (169513/1000000)⟩, ⟨47, true, (126973/1000000)⟩, ⟨58, true, (1753/6250)⟩, ⟨379, true, (11963/62500)⟩, ⟨369, true, (16939/125000)⟩, ⟨179, true, (31731/200000)⟩, ⟨178, true, (123559/1000000)⟩, ⟨56, true, (81027/500000)⟩, ⟨46, true, (52061/500000)⟩, ⟨69, true, (144733/1000000)⟩, ⟨129, true, (1994/15625)⟩, ⟨569, true, (166121/1000000)⟩, ⟨15, true, (99699/1000000)⟩, ⟨14, true, (202731/1000000)⟩, ⟨157, true, (123491/1000000)⟩, ⟨347, true, (147787/1000000)⟩, ⟨247, true, (105357/500000)⟩, ⟨489, true, (27559/250000)⟩, ⟨248, true, (23849/250000)⟩, ⟨48, true, (111171/1000000)⟩, ⟨389, true, (7483/40000)⟩, ⟨358, true, (22243/125000)⟩, ⟨246, true, (84489/500000)⟩, ⟨234, true, (54373/500000)⟩, ⟨127, true, (65117/200000)⟩, ⟨38, true, (78293/250000)⟩, ⟨37, true, (159477/500000)⟩, ⟨13, true, (151023/500000)⟩, ⟨27, true, (298213/1000000)⟩, ⟨249, true, (144497/200000)⟩, ⟨279, false, (273751/500000)⟩, ⟨278, true, (169363/1000000)⟩, ⟨237, true, (42343/250000)⟩, ⟨279, true, (368773/1000000)⟩, ⟨267, true, (12697/125000)⟩, ⟨17, true, (8701/62500)⟩, ⟨16, true, (58023/500000)⟩, ⟨135, false, (684781/1000000)⟩, ⟨148, true, (6563/50000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨259, false, (750571/1000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (740557431/3437500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 35, 39, 40, 41, 43, 44, 46, 47, 48, 52, 53, 54, 59, 68, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [91, 8, 15, 6, 30, 66, 40], ⟨79, true, (89407/500000)⟩⟩, ⟨.polynomial 41, [91, 13, 8], ⟨39, true, (74649/200000)⟩⟩, ⟨.polynomial 81, [6, 1, 71], ⟨49, true, (398787/1000000)⟩⟩, ⟨.polynomial 43, [89, 83, 10], ⟨239, true, (40189/125000)⟩⟩, ⟨.polynomial 44, [23, 6, 78], ⟨245, true, (431451/1000000)⟩⟩, ⟨.polynomial 46, [88, 85, 19], ⟨259, true, (352121/1000000)⟩⟩, ⟨.polynomial 47, [88, 87, 7], ⟨128, true, (307717/1000000)⟩⟩, ⟨.polynomial 49, [88, 87, 7], ⟨289, true, (366091/1000000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (366091/1000000)⟩, ⟨128, true, (307717/1000000)⟩, ⟨259, true, (352121/1000000)⟩, ⟨245, true, (431451/1000000)⟩, ⟨239, true, (40189/125000)⟩, ⟨49, true, (398787/1000000)⟩, ⟨39, true, (74649/200000)⟩, ⟨79, true, (89407/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [26, 84, 82], ⟨345, true, (333787/1000000)⟩⟩, ⟨.polynomial 51, [27, 15, 78], ⟨349, true, (86439/200000)⟩⟩, ⟨.polynomial 52, [84, 81, 27], ⟨145, true, (309491/1000000)⟩⟩, ⟨.polynomial 53, [82, 80, 19], ⟨149, true, (68931/200000)⟩⟩, ⟨.polynomial 82, [6, 76], ⟨59, true, (5731/50000)⟩⟩, ⟨.polynomial 54, [44, 46], ⟨29, true, (138611/1000000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (690509/1000000)⟩⟩, ⟨.polynomial 56, [6], ⟨135, false, (666213/1000000)⟩⟩]
def state17 : List Endpoint := [⟨135, false, (666213/1000000)⟩, ⟨134, false, (690509/1000000)⟩, ⟨29, true, (138611/1000000)⟩, ⟨59, true, (5731/50000)⟩, ⟨149, true, (68931/200000)⟩, ⟨145, true, (309491/1000000)⟩, ⟨349, true, (86439/200000)⟩, ⟨345, true, (333787/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 41, 27, 108, 44, 101, 94], ⟨368, true, (146919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [81, 100, 27, 109, 46, 52, 93], ⟨367, true, (141391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 99, 106, 110, 22, 37, 88], ⟨467, true, (23693/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [82, 100, 107, 111, 57, 46, 28], ⟨167, true, (20013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 95, 59, 110, 42, 98, 61], ⟨468, true, (5049/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 96, 60, 111, 26, 45, 89], ⟨568, true, (197747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 5, 110, 112, 37, 99, 90], ⟨156, true, (173793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 98, 105, 109, 18, 14, 12], ⟨456, true, (13207/40000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (13207/40000)⟩, ⟨156, true, (173793/1000000)⟩, ⟨568, true, (197747/1000000)⟩, ⟨468, true, (5049/50000)⟩, ⟨167, true, (20013/125000)⟩, ⟨467, true, (23693/200000)⟩, ⟨367, true, (141391/1000000)⟩, ⟨368, true, (146919/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 99, 106, 110, 56, 14, 12], ⟨469, true, (410471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 100, 107, 111, 61, 31, 33], ⟨679, true, (193003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 101, 108, 112, 18, 49, 29], ⟨689, true, (99899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 34, 107, 113, 120, 57, 116], ⟨16, true, (118901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [79, 3, 108, 53, 79], ⟨246, false, (372897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [80, 4, 109, 54, 23, 101], ⟨569, true, (87397/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [80, 0, 110, 113, 56, 21, 20], ⟨346, true, (176707/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [64, 5, 111, 68, 50, 63], ⟨246, true, (21229/125000)⟩⟩]
def state19 : List Endpoint := [⟨246, true, (21229/125000)⟩, ⟨346, true, (176707/1000000)⟩, ⟨569, true, (87397/500000)⟩, ⟨246, false, (372897/1000000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨689, true, (99899/500000)⟩, ⟨679, true, (193003/1000000)⟩, ⟨469, true, (410471/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [65, 6, 112, 69, 66, 24], ⟨268, true, (96687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [81, 107, 109, 51, 63, 49, 48], ⟨17, true, (7511/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [82, 108, 110, 52, 32, 31, 21], ⟨79, true, (102209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [83, 109, 111, 53, 121, 3, 118], ⟨267, true, (10571/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [84, 110, 112, 54, 32, 68, 30], ⟨279, true, (79179/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [85, 111, 113, 55, 114, 26], ⟨157, true, (123607/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [83, 0, 109, 112, 49, 48, 10], ⟨67, true, (116151/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [83, 47, 108, 110, 65, 126, 35], ⟨237, true, (176321/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (176321/1000000)⟩, ⟨67, true, (116151/1000000)⟩, ⟨157, true, (123607/1000000)⟩, ⟨279, true, (79179/200000)⟩, ⟨267, true, (10571/100000)⟩, ⟨79, true, (102209/500000)⟩, ⟨17, true, (7511/50000)⟩, ⟨268, true, (96687/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨237, true, (176321/1000000)⟩, ⟨67, true, (116151/1000000)⟩, ⟨157, true, (123607/1000000)⟩, ⟨279, true, (79179/200000)⟩, ⟨267, true, (10571/100000)⟩, ⟨79, true, (102209/500000)⟩, ⟨17, true, (7511/50000)⟩, ⟨268, true, (96687/1000000)⟩, ⟨346, true, (176707/1000000)⟩, ⟨569, true, (87397/500000)⟩, ⟨246, false, (372897/1000000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨689, true, (99899/500000)⟩, ⟨469, true, (410471/1000000)⟩, ⟨456, true, (13207/40000)⟩, ⟨156, true, (173793/1000000)⟩, ⟨568, true, (197747/1000000)⟩, ⟨468, true, (5049/50000)⟩, ⟨167, true, (20013/125000)⟩, ⟨467, true, (23693/200000)⟩, ⟨367, true, (141391/1000000)⟩, ⟨368, true, (146919/1000000)⟩, ⟨135, false, (666213/1000000)⟩, ⟨134, false, (690509/1000000)⟩, ⟨29, true, (138611/1000000)⟩, ⟨149, true, (68931/200000)⟩, ⟨349, true, (86439/200000)⟩, ⟨289, true, (366091/1000000)⟩, ⟨128, true, (307717/1000000)⟩, ⟨239, true, (40189/125000)⟩, ⟨39, true, (74649/200000)⟩, ⟨168, true, (121717/1000000)⟩, ⟨257, true, (127737/1000000)⟩, ⟨47, true, (126973/1000000)⟩, ⟨379, true, (11963/62500)⟩, ⟨179, true, (31731/200000)⟩, ⟨46, true, (52061/500000)⟩, ⟨129, true, (1994/15625)⟩, ⟨247, true, (105357/500000)⟩, ⟨489, true, (27559/250000)⟩, ⟨248, true, (23849/250000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 36, 38, 41, 42, 44, 46, 48, 51, 53, 59, 60, 61, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [43, 35, 64, 66, 40, 28, 27], ⟨278, true, (180613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [44, 36, 65, 67, 49, 38], ⟨279, false, (272311/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [45, 37, 66, 68, 76, 28], ⟨347, true, (153507/1000000)⟩⟩, ⟨.polynomial 57, [7, 22], ⟨249, true, (29241/40000)⟩⟩, ⟨.polynomial 58, [90, 5, 8], ⟨27, true, (314861/1000000)⟩⟩, ⟨.polynomial 59, [89, 41, 13], ⟨34, true, (373829/1000000)⟩⟩, ⟨.polynomial 60, [90, 17, 76], ⟨13, true, (304901/1000000)⟩⟩, ⟨.polynomial 61, [91, 8, 27], ⟨37, true, (175271/500000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (175271/500000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨34, true, (373829/1000000)⟩, ⟨27, true, (314861/1000000)⟩, ⟨249, true, (29241/40000)⟩, ⟨347, true, (153507/1000000)⟩, ⟨279, false, (272311/500000)⟩, ⟨278, true, (180613/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [92, 90, 29], ⟨38, true, (332919/1000000)⟩⟩, ⟨.polynomial 83, [42, 14, 73], ⟨49, true, (424391/1000000)⟩⟩, ⟨.polynomial 64, [58, 13, 74], ⟨247, false, (387473/1000000)⟩⟩, ⟨.polynomial 84, [88, 87, 26], ⟨125, true, (359793/1000000)⟩⟩, ⟨.polynomial 65, [89, 87, 21], ⟨259, true, (180397/500000)⟩⟩, ⟨.polynomial 66, [89, 17, 31], ⟨127, true, (179407/500000)⟩⟩, ⟨.polynomial 85, [90, 21, 45], ⟨128, true, (77851/250000)⟩⟩, ⟨.polynomial 67, [22, 90, 27], ⟨289, true, (77897/200000)⟩⟩]
def state22 : List Endpoint := [⟨289, true, (77897/200000)⟩, ⟨128, true, (77851/250000)⟩, ⟨127, true, (179407/500000)⟩, ⟨259, true, (180397/500000)⟩, ⟨125, true, (359793/1000000)⟩, ⟨247, false, (387473/1000000)⟩, ⟨49, true, (424391/1000000)⟩, ⟨38, true, (332919/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 1, [13, 87, 85], ⟨345, true, (339507/1000000)⟩⟩, ⟨.polynomial 68, [14, 51, 81], ⟨349, true, (87583/200000)⟩⟩, ⟨.polynomial 69, [87, 84, 20], ⟨145, true, (309607/1000000)⟩⟩, ⟨.polynomial 6, [98, 15, 48, 59, 66], ⟨234, true, (56287/500000)⟩⟩, ⟨.polynomial 70, [58, 95, 16, 24, 18], ⟨246, true, (11117/62500)⟩⟩, ⟨.polynomial 86, [25, 5, 96, 20, 19], ⟨268, true, (106439/1000000)⟩⟩, ⟨.polynomial 7, [107, 95, 13, 5, 81], ⟨358, true, (23653/125000)⟩⟩, ⟨.polynomial 9, [14, 5, 53, 96, 82], ⟨389, true, (108669/500000)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (108669/500000)⟩, ⟨358, true, (23653/125000)⟩, ⟨268, true, (106439/1000000)⟩, ⟨246, true, (11117/62500)⟩, ⟨234, true, (56287/500000)⟩, ⟨145, true, (309607/1000000)⟩, ⟨349, true, (87583/200000)⟩, ⟨345, true, (339507/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [18, 89, 57, 97, 66], ⟨48, true, (123821/1000000)⟩⟩, ⟨.polynomial 73, [5, 64, 21, 98, 70], ⟨248, true, (48709/500000)⟩⟩, ⟨.polynomial 13, [0, 93, 22, 94, 76], ⟨489, true, (111659/1000000)⟩⟩, ⟨.polynomial 87, [105, 92, 1, 93, 16], ⟨148, true, (68317/500000)⟩⟩, ⟨.polynomial 14, [106, 92, 24, 94, 71], ⟨247, true, (212221/1000000)⟩⟩, ⟨.polynomial 16, [103, 93, 11, 95, 72], ⟨347, true, (38629/250000)⟩⟩, ⟨.polynomial 20, [23, 55, 113, 104, 74], ⟨14, true, (211317/1000000)⟩⟩, ⟨.polynomial 21, [24, 94, 114, 103, 75], ⟨15, true, (100083/1000000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (100083/1000000)⟩, ⟨14, true, (211317/1000000)⟩, ⟨347, true, (38629/250000)⟩, ⟨247, true, (212221/1000000)⟩, ⟨148, true, (68317/500000)⟩, ⟨489, true, (111659/1000000)⟩, ⟨248, true, (48709/500000)⟩, ⟨48, true, (123821/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 74, [109, 45, 107, 46, 42], ⟨569, true, (46179/250000)⟩⟩, ⟨.polynomial 88, [19, 98, 32, 99, 22], ⟨178, true, (129471/1000000)⟩⟩, ⟨.polynomial 22, [20, 98, 37, 100, 23], ⟨179, true, (90571/500000)⟩⟩, ⟨.polynomial 23, [59, 60, 118, 31, 88], ⟨129, true, (137981/1000000)⟩⟩, ⟨.polynomial 89, [66, 61, 119, 18, 89], ⟨139, true, (100941/500000)⟩⟩, ⟨.polynomial 25, [62, 123, 1, 73, 33, 48, 86], ⟨69, true, (152237/1000000)⟩⟩, ⟨.polynomial 26, [12, 0, 11, 124, 34, 120, 85], ⟨46, true, (26587/250000)⟩⟩, ⟨.polynomial 90, [64, 123, 2, 0, 21, 50, 62], ⟨69, true, (152917/1000000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (152917/1000000)⟩, ⟨46, true, (26587/250000)⟩, ⟨69, true, (152237/1000000)⟩, ⟨139, true, (100941/500000)⟩, ⟨129, true, (137981/1000000)⟩, ⟨179, true, (90571/500000)⟩, ⟨178, true, (129471/1000000)⟩, ⟨569, true, (46179/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 91, [23, 25, 21, 119, 112, 14, 63], ⟨258, true, (128277/500000)⟩⟩, ⟨.polynomial 92, [58, 65, 123, 37, 16, 116, 88], ⟨46, true, (106687/1000000)⟩⟩, ⟨.polynomial 32, [67, 122, 6, 50, 38, 112, 91], ⟨369, true, (71027/500000)⟩⟩, ⟨.polynomial 33, [110, 43, 30, 13, 39, 114, 93], ⟨379, true, (203089/1000000)⟩⟩, ⟨.polynomial 78, [129, 16, 21, 13, 35, 25, 67], ⟨58, true, (301063/1000000)⟩⟩, ⟨.polynomial 34, [130, 111, 13, 15, 38, 114, 67], ⟨47, true, (132007/1000000)⟩⟩, ⟨.polynomial 93, [34, 111, 31, 115, 5, 112, 35], ⟨158, true, (8907/40000)⟩⟩, ⟨.polynomial 35, [32, 111, 31, 113, 11, 112, 36], ⟨189, true, (100671/500000)⟩⟩]
def state26 : List Endpoint := [⟨189, true, (100671/500000)⟩, ⟨158, true, (8907/40000)⟩, ⟨47, true, (132007/1000000)⟩, ⟨58, true, (301063/1000000)⟩, ⟨379, true, (203089/1000000)⟩, ⟨369, true, (71027/500000)⟩, ⟨46, true, (106687/1000000)⟩, ⟨258, true, (128277/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨189, true, (100671/500000)⟩, ⟨158, true, (8907/40000)⟩, ⟨47, true, (132007/1000000)⟩, ⟨58, true, (301063/1000000)⟩, ⟨379, true, (203089/1000000)⟩, ⟨369, true, (71027/500000)⟩, ⟨46, true, (106687/1000000)⟩, ⟨69, true, (152917/1000000)⟩, ⟨129, true, (137981/1000000)⟩, ⟨179, true, (90571/500000)⟩, ⟨178, true, (129471/1000000)⟩, ⟨569, true, (46179/250000)⟩, ⟨15, true, (100083/1000000)⟩, ⟨14, true, (211317/1000000)⟩, ⟨347, true, (38629/250000)⟩, ⟨247, true, (212221/1000000)⟩, ⟨148, true, (68317/500000)⟩, ⟨489, true, (111659/1000000)⟩, ⟨248, true, (48709/500000)⟩, ⟨48, true, (123821/1000000)⟩, ⟨389, true, (108669/500000)⟩, ⟨358, true, (23653/125000)⟩, ⟨268, true, (106439/1000000)⟩, ⟨246, true, (11117/62500)⟩, ⟨234, true, (56287/500000)⟩, ⟨127, true, (179407/500000)⟩, ⟨125, true, (359793/1000000)⟩, ⟨49, true, (424391/1000000)⟩, ⟨38, true, (332919/1000000)⟩, ⟨37, true, (175271/500000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨27, true, (314861/1000000)⟩, ⟨249, true, (29241/40000)⟩, ⟨279, false, (272311/500000)⟩, ⟨278, true, (180613/1000000)⟩, ⟨237, true, (176321/1000000)⟩, ⟨279, true, (79179/200000)⟩, ⟨267, true, (10571/100000)⟩, ⟨17, true, (7511/50000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨469, true, (410471/1000000)⟩, ⟨568, true, (197747/1000000)⟩, ⟨368, true, (146919/1000000)⟩, ⟨149, true, (68931/200000)⟩, ⟨239, true, (40189/125000)⟩, ⟨257, true, (127737/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 36, 38, 39, 40, 41, 43, 44, 46, 47, 48, 51, 52, 54, 59, 61, 64, 69, 73, 77, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [90, 69, 76, 27, 29, 72, 50], ⟨57, true, (140797/1000000)⟩⟩, ⟨.polynomial 95, [27, 70, 26, 73, 46, 44, 54], ⟨157, true, (63247/500000)⟩⟩, ⟨.polynomial 37, [26, 69, 34, 78, 46, 76, 52], ⟨257, true, (131299/1000000)⟩⟩, ⟨.polynomial 39, [80, 90, 15, 45, 33, 44, 66], ⟨168, true, (33087/250000)⟩⟩, ⟨.polynomial 79, [82, 11, 23, 9, 32, 44, 68], ⟨689, true, (202843/1000000)⟩⟩, ⟨.polynomial 96, [96, 11, 28], ⟨24, true, (377559/1000000)⟩⟩, ⟨.polynomial 41, [95, 13, 11], ⟨39, true, (387971/1000000)⟩⟩, ⟨.polynomial 43, [92, 87, 12], ⟨239, true, (164027/500000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (164027/500000)⟩, ⟨39, true, (387971/1000000)⟩, ⟨24, true, (377559/1000000)⟩, ⟨689, true, (202843/1000000)⟩, ⟨168, true, (33087/250000)⟩, ⟨257, true, (131299/1000000)⟩, ⟨157, true, (63247/500000)⟩, ⟨57, true, (140797/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [23, 5, 82], ⟨245, true, (10913/25000)⟩⟩, ⟨.polynomial 97, [32, 62, 89], ⟨469, false, (75687/125000)⟩⟩, ⟨.polynomial 46, [92, 90, 21], ⟨259, true, (92679/250000)⟩⟩, ⟨.polynomial 47, [92, 33, 7], ⟨128, true, (331787/1000000)⟩⟩, ⟨.polynomial 49, [34, 92, 7], ⟨289, true, (201141/500000)⟩⟩, ⟨.polynomial 50, [27, 89, 87], ⟨345, true, (85129/250000)⟩⟩, ⟨.polynomial 51, [28, 18, 83], ⟨349, true, (90121/200000)⟩⟩, ⟨.polynomial 52, [89, 86, 13], ⟨145, true, (156247/500000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (156247/500000)⟩, ⟨349, true, (90121/200000)⟩, ⟨345, true, (85129/250000)⟩, ⟨289, true, (201141/500000)⟩, ⟨128, true, (331787/1000000)⟩, ⟨259, true, (92679/250000)⟩, ⟨469, false, (75687/125000)⟩, ⟨245, true, (10913/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [87, 64, 25], ⟨479, false, (126493/500000)⟩⟩, ⟨.polynomial 53, [88, 86, 26], ⟨149, true, (183571/500000)⟩⟩, ⟨.polynomial 54, [49, 51], ⟨29, true, (36809/250000)⟩⟩, ⟨.polynomial 98, [1, 9], ⟨169, true, (149837/1000000)⟩⟩, ⟨.polynomial 55, [4], ⟨134, false, (343753/500000)⟩⟩, ⟨.polynomial 56, [7], ⟨135, false, (164871/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 45, 28, 113, 50, 106, 100], ⟨368, true, (154847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 45, 110, 114, 36, 106, 39], ⟨146, true, (207261/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (207261/1000000)⟩, ⟨368, true, (154847/1000000)⟩, ⟨135, false, (164871/250000)⟩, ⟨134, false, (343753/500000)⟩, ⟨169, true, (149837/1000000)⟩, ⟨29, true, (36809/250000)⟩, ⟨149, true, (183571/500000)⟩, ⟨479, false, (126493/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 46, 111, 115, 26, 39, 94], ⟨467, true, (12051/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [90, 47, 112, 116, 63, 50, 35], ⟨167, true, (4299/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 101, 65, 115, 45, 104, 42], ⟨468, true, (10353/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [89, 102, 66, 116, 30, 48, 28], ⟨568, true, (52443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 5, 115, 117, 40, 105, 29], ⟨156, true, (87617/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [88, 103, 28, 31, 59, 8, 7], ⟨137, false, (274193/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [87, 105, 111, 115, 21, 16, 14], ⟨456, true, (333997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 106, 112, 116, 63, 16, 13], ⟨469, true, (430409/1000000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (430409/1000000)⟩, ⟨456, true, (333997/1000000)⟩, ⟨137, false, (274193/500000)⟩, ⟨156, true, (87617/500000)⟩, ⟨568, true, (52443/250000)⟩, ⟨468, true, (10353/100000)⟩, ⟨167, true, (4299/25000)⟩, ⟨467, true, (12051/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 107, 113, 117, 68, 36, 41], ⟨679, true, (107309/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [90, 108, 114, 118, 20, 53, 33], ⟨689, true, (116011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [90, 39, 114, 119, 126, 64, 122], ⟨16, true, (23851/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [88, 3, 115, 58, 88], ⟨246, false, (352959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [89, 4, 116, 59, 25, 108], ⟨569, true, (95969/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [90, 106, 73, 52, 31, 95], ⟨47, false, (330859/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [71, 5, 118, 75, 73, 30], ⟨236, true, (93783/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [72, 6, 119, 76, 54, 71], ⟨246, true, (178129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨246, true, (178129/1000000)⟩, ⟨236, true, (93783/1000000)⟩, ⟨47, false, (330859/1000000)⟩, ⟨569, true, (95969/500000)⟩, ⟨246, false, (352959/1000000)⟩, ⟨16, true, (23851/200000)⟩, ⟨689, true, (116011/500000)⟩, ⟨679, true, (107309/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨246, true, (178129/1000000)⟩, ⟨236, true, (93783/1000000)⟩, ⟨47, false, (330859/1000000)⟩, ⟨569, true, (95969/500000)⟩, ⟨246, false, (352959/1000000)⟩, ⟨16, true, (23851/200000)⟩, ⟨689, true, (116011/500000)⟩, ⟨679, true, (107309/500000)⟩, ⟨469, true, (430409/1000000)⟩, ⟨456, true, (333997/1000000)⟩, ⟨137, false, (274193/500000)⟩, ⟨156, true, (87617/500000)⟩, ⟨568, true, (52443/250000)⟩, ⟨468, true, (10353/100000)⟩, ⟨167, true, (4299/25000)⟩, ⟨467, true, (12051/100000)⟩, ⟨146, true, (207261/1000000)⟩, ⟨368, true, (154847/1000000)⟩, ⟨135, false, (164871/250000)⟩, ⟨134, false, (343753/500000)⟩, ⟨169, true, (149837/1000000)⟩, ⟨29, true, (36809/250000)⟩, ⟨149, true, (183571/500000)⟩, ⟨479, false, (126493/500000)⟩, ⟨145, true, (156247/500000)⟩, ⟨349, true, (90121/200000)⟩, ⟨289, true, (201141/500000)⟩, ⟨128, true, (331787/1000000)⟩, ⟨259, true, (92679/250000)⟩, ⟨239, true, (164027/500000)⟩, ⟨39, true, (387971/1000000)⟩, ⟨168, true, (33087/250000)⟩, ⟨257, true, (131299/1000000)⟩, ⟨47, true, (132007/1000000)⟩, ⟨379, true, (203089/1000000)⟩, ⟨369, true, (71027/500000)⟩, ⟨46, true, (106687/1000000)⟩, ⟨129, true, (137981/1000000)⟩, ⟨179, true, (90571/500000)⟩, ⟨15, true, (100083/1000000)⟩, ⟨14, true, (211317/1000000)⟩, ⟨347, true, (38629/250000)⟩, ⟨247, true, (212221/1000000)⟩, ⟨489, true, (111659/1000000)⟩, ⟨248, true, (48709/500000)⟩, ⟨234, true, (56287/500000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨249, true, (29241/40000)⟩, ⟨279, false, (272311/500000)⟩, ⟨278, true, (180613/1000000)⟩, ⟨267, true, (10571/100000)⟩, ⟨179, false, (42641/125000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 36, 37, 42, 44, 45, 46, 48, 49, 52, 53, 54, 55, 57, 58, 64, 70, 72, 73, 74, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [48, 7, 84, 50, 49, 26], ⟨268, true, (108923/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [49, 8, 85, 51, 46, 42, 26], ⟨346, true, (185347/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [50, 9, 86, 52, 61, 77, 24], ⟨146, false, (469157/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [51, 10, 87, 53, 61, 26], ⟨469, false, (299909/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [60, 82, 84, 45, 50, 44, 43], ⟨17, true, (15237/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 83, 85, 46, 6, 5, 91], ⟨267, true, (107213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [62, 84, 86, 47, 35, 53, 34], ⟨279, true, (406447/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 45, 80, 82, 52, 95, 36], ⟨237, true, (11247/62500)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (11247/62500)⟩, ⟨279, true, (406447/1000000)⟩, ⟨267, true, (107213/1000000)⟩, ⟨17, true, (15237/100000)⟩, ⟨469, false, (299909/500000)⟩, ⟨146, false, (469157/1000000)⟩, ⟨346, true, (185347/1000000)⟩, ⟨268, true, (108923/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 46, 81, 83, 52, 35, 34], ⟨278, true, (192553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [62, 47, 82, 84, 67, 46], ⟨279, false, (542793/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [63, 48, 83, 85, 93, 35], ⟨347, true, (31351/200000)⟩⟩, ⟨.polynomial 57, [5, 26], ⟨249, true, (734573/1000000)⟩⟩, ⟨.polynomial 59, [103, 48, 10], ⟨34, true, (192517/500000)⟩⟩, ⟨.polynomial 60, [104, 18, 92], ⟨13, true, (61051/200000)⟩⟩, ⟨.polynomial 62, [105, 103, 31], ⟨38, true, (340847/1000000)⟩⟩, ⟨.polynomial 99, [16, 99, 50], ⟨239, true, (328837/1000000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (328837/1000000)⟩, ⟨38, true, (340847/1000000)⟩, ⟨13, true, (61051/200000)⟩, ⟨34, true, (192517/500000)⟩, ⟨249, true, (734573/1000000)⟩, ⟨347, true, (31351/200000)⟩, ⟨279, false, (542793/1000000)⟩, ⟨278, true, (192553/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 100, [16, 101, 32], ⟨124, true, (47839/100000)⟩⟩, ⟨.polynomial 64, [75, 10, 90], ⟨247, false, (376921/1000000)⟩⟩, ⟨.polynomial 84, [104, 103, 29], ⟨125, true, (180617/500000)⟩⟩, ⟨.polynomial 65, [105, 103, 22], ⟨259, true, (188969/500000)⟩⟩, ⟨.polynomial 66, [105, 14, 34], ⟨127, true, (372173/1000000)⟩⟩, ⟨.polynomial 85, [106, 20, 52], ⟨128, true, (334271/1000000)⟩⟩, ⟨.polynomial 101, [16, 106, 29], ⟨279, true, (414831/1000000)⟩⟩, ⟨.polynomial 101, [13, 17, 107], ⟨679, false, (17129/50000)⟩⟩]
def state34 : List Endpoint := [⟨679, false, (17129/50000)⟩, ⟨279, true, (414831/1000000)⟩, ⟨128, true, (334271/1000000)⟩, ⟨127, true, (372173/1000000)⟩, ⟨259, true, (188969/500000)⟩, ⟨125, true, (180617/500000)⟩, ⟨247, false, (376921/1000000)⟩, ⟨124, true, (47839/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [23, 108, 30], ⟨289, true, (86789/200000)⟩⟩, ⟨.polynomial 68, [14, 59, 98], ⟨349, true, (113211/250000)⟩⟩, ⟨.polynomial 6, [113, 14, 10, 70, 83], ⟨234, true, (57253/500000)⟩⟩, ⟨.polynomial 102, [19, 111, 11, 21, 17], ⟨236, true, (11973/125000)⟩⟩, ⟨.polynomial 70, [70, 112, 16, 22, 18], ⟨246, true, (90727/500000)⟩⟩, ⟨.polynomial 86, [23, 4, 113, 20, 19], ⟨268, true, (7419/62500)⟩⟩, ⟨.polynomial 9, [15, 4, 60, 112, 98], ⟨389, true, (114647/500000)⟩⟩, ⟨.polynomial 11, [18, 105, 64, 113, 83], ⟨48, true, (31959/250000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (31959/250000)⟩, ⟨389, true, (114647/500000)⟩, ⟨268, true, (7419/62500)⟩, ⟨246, true, (90727/500000)⟩, ⟨236, true, (11973/125000)⟩, ⟨234, true, (57253/500000)⟩, ⟨349, true, (113211/250000)⟩, ⟨289, true, (86789/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨48, true, (31959/250000)⟩, ⟨389, true, (114647/500000)⟩, ⟨268, true, (7419/62500)⟩, ⟨246, true, (90727/500000)⟩, ⟨236, true, (11973/125000)⟩, ⟨234, true, (57253/500000)⟩, ⟨349, true, (113211/250000)⟩, ⟨289, true, (86789/200000)⟩, ⟨679, false, (17129/50000)⟩, ⟨279, true, (414831/1000000)⟩, ⟨128, true, (334271/1000000)⟩, ⟨127, true, (372173/1000000)⟩, ⟨259, true, (188969/500000)⟩, ⟨125, true, (180617/500000)⟩, ⟨247, false, (376921/1000000)⟩, ⟨124, true, (47839/100000)⟩, ⟨239, true, (328837/1000000)⟩, ⟨38, true, (340847/1000000)⟩, ⟨13, true, (61051/200000)⟩, ⟨34, true, (192517/500000)⟩, ⟨249, true, (734573/1000000)⟩, ⟨279, false, (542793/1000000)⟩, ⟨278, true, (192553/1000000)⟩, ⟨237, true, (11247/62500)⟩, ⟨267, true, (107213/1000000)⟩, ⟨17, true, (15237/100000)⟩, ⟨469, false, (299909/500000)⟩, ⟨146, false, (469157/1000000)⟩, ⟨346, true, (185347/1000000)⟩, ⟨47, false, (330859/1000000)⟩, ⟨246, false, (352959/1000000)⟩, ⟨16, true, (23851/200000)⟩, ⟨689, true, (116011/500000)⟩, ⟨469, true, (430409/1000000)⟩, ⟨456, true, (333997/1000000)⟩, ⟨137, false, (274193/500000)⟩, ⟨568, true, (52443/250000)⟩, ⟨468, true, (10353/100000)⟩, ⟨167, true, (4299/25000)⟩, ⟨146, true, (207261/1000000)⟩, ⟨368, true, (154847/1000000)⟩, ⟨135, false, (164871/250000)⟩, ⟨134, false, (343753/500000)⟩, ⟨169, true, (149837/1000000)⟩, ⟨29, true, (36809/250000)⟩, ⟨149, true, (183571/500000)⟩, ⟨145, true, (156247/500000)⟩, ⟨39, true, (387971/1000000)⟩, ⟨257, true, (131299/1000000)⟩, ⟨46, true, (106687/1000000)⟩, ⟨489, true, (111659/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 62, 64, 68, 75, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 73, [5, 50, 20, 81, 54], ⟨248, true, (49137/500000)⟩⟩, ⟨.polynomial 13, [0, 76, 21, 77, 60], ⟨489, true, (112253/1000000)⟩⟩, ⟨.polynomial 87, [17, 75, 1, 76, 16], ⟨148, true, (142283/1000000)⟩⟩, ⟨.polynomial 16, [85, 75, 9, 77, 55], ⟨347, true, (3143/20000)⟩⟩, ⟨.polynomial 20, [22, 49, 91, 86, 57], ⟨14, true, (110721/500000)⟩⟩, ⟨.polynomial 21, [23, 76, 92, 85, 58], ⟨15, true, (100131/1000000)⟩⟩, ⟨.polynomial 74, [90, 39, 89, 40, 36], ⟨569, true, (20141/100000)⟩⟩, ⟨.polynomial 103, [31, 50, 90, 45, 15], ⟨126, true, (46787/500000)⟩⟩]
def state36 : List Endpoint := [⟨126, true, (46787/500000)⟩, ⟨569, true, (20141/100000)⟩, ⟨15, true, (100131/1000000)⟩, ⟨14, true, (110721/500000)⟩, ⟨347, true, (3143/20000)⟩, ⟨148, true, (142283/1000000)⟩, ⟨489, true, (112253/1000000)⟩, ⟨248, true, (49137/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 88, [19, 81, 30, 82, 22], ⟨178, true, (69669/500000)⟩⟩, ⟨.polynomial 22, [20, 81, 18, 83, 60], ⟨247, true, (53639/250000)⟩⟩, ⟨.polynomial 22, [21, 82, 19, 84, 24], ⟨179, true, (97091/500000)⟩⟩, ⟨.polynomial 23, [55, 56, 98, 31, 73], ⟨129, true, (18233/125000)⟩⟩, ⟨.polynomial 89, [59, 57, 99, 18, 74], ⟨139, true, (43997/200000)⟩⟩, ⟨.polynomial 25, [58, 103, 1, 62, 33, 44, 71], ⟨69, true, (156767/1000000)⟩⟩, ⟨.polynomial 26, [13, 0, 12, 104, 34, 100, 70], ⟨46, true, (26861/250000)⟩⟩, ⟨.polynomial 90, [60, 103, 2, 0, 21, 46, 57], ⟨69, true, (162593/1000000)⟩⟩]
def state37 : List Endpoint := [⟨69, true, (162593/1000000)⟩, ⟨46, true, (26861/250000)⟩, ⟨69, true, (156767/1000000)⟩, ⟨139, true, (43997/200000)⟩, ⟨129, true, (18233/125000)⟩, ⟨179, true, (97091/500000)⟩, ⟨247, true, (53639/250000)⟩, ⟨178, true, (69669/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 92, [53, 60, 102, 36, 16, 99, 72], ⟨46, true, (6807/62500)⟩⟩, ⟨.polynomial 104, [63, 100, 56, 29, 51, 5, 74], ⟨156, true, (35627/200000)⟩⟩, ⟨.polynomial 32, [63, 22, 6, 46, 38, 96, 76], ⟨369, true, (74507/500000)⟩⟩, ⟨.polynomial 33, [94, 42, 31, 15, 39, 98, 78], ⟨379, true, (104669/500000)⟩⟩, ⟨.polynomial 105, [111, 53, 8, 3, 107, 23, 47], ⟨29, true, (155149/1000000)⟩⟩, ⟨.polynomial 34, [110, 95, 15, 17, 39, 98, 62], ⟨47, true, (26763/200000)⟩⟩, ⟨.polynomial 106, [40, 94, 109, 18, 69, 96, 51], ⟨139, true, (239029/1000000)⟩⟩, ⟨.polynomial 35, [33, 95, 30, 97, 11, 96, 37], ⟨189, true, (3524/15625)⟩⟩]
def state38 : List Endpoint := [⟨189, true, (3524/15625)⟩, ⟨139, true, (239029/1000000)⟩, ⟨47, true, (26763/200000)⟩, ⟨29, true, (155149/1000000)⟩, ⟨379, true, (104669/500000)⟩, ⟨369, true, (74507/500000)⟩, ⟨156, true, (35627/200000)⟩, ⟨46, true, (6807/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 95, [37, 96, 35, 99, 72, 69, 81], ⟨157, true, (66417/500000)⟩⟩, ⟨.polynomial 107, [44, 0, 20, 104, 43, 102, 67], ⟨57, true, (3641/25000)⟩⟩, ⟨.polynomial 37, [31, 96, 46, 105, 42, 103, 80], ⟨257, true, (66371/500000)⟩⟩, ⟨.polynomial 39, [107, 113, 21, 67, 45, 63, 93], ⟨168, true, (137543/1000000)⟩⟩, ⟨.polynomial 96, [118, 11, 31], ⟨24, true, (191683/500000)⟩⟩, ⟨.polynomial 41, [117, 13, 10], ⟨39, true, (404607/1000000)⟩⟩, ⟨.polynomial 108, [34, 22, 108], ⟨123, true, (141179/500000)⟩⟩, ⟨.polynomial 43, [35, 114, 12], ⟨239, true, (168899/500000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (168899/500000)⟩, ⟨123, true, (141179/500000)⟩, ⟨39, true, (404607/1000000)⟩, ⟨24, true, (191683/500000)⟩, ⟨168, true, (137543/1000000)⟩, ⟨257, true, (66371/500000)⟩, ⟨57, true, (3641/25000)⟩, ⟨157, true, (66417/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨239, true, (168899/500000)⟩, ⟨123, true, (141179/500000)⟩, ⟨39, true, (404607/1000000)⟩, ⟨24, true, (191683/500000)⟩, ⟨168, true, (137543/1000000)⟩, ⟨257, true, (66371/500000)⟩, ⟨57, true, (3641/25000)⟩, ⟨157, true, (66417/500000)⟩, ⟨189, true, (3524/15625)⟩, ⟨139, true, (239029/1000000)⟩, ⟨47, true, (26763/200000)⟩, ⟨29, true, (155149/1000000)⟩, ⟨379, true, (104669/500000)⟩, ⟨369, true, (74507/500000)⟩, ⟨156, true, (35627/200000)⟩, ⟨46, true, (6807/62500)⟩, ⟨129, true, (18233/125000)⟩, ⟨179, true, (97091/500000)⟩, ⟨247, true, (53639/250000)⟩, ⟨178, true, (69669/500000)⟩, ⟨126, true, (46787/500000)⟩, ⟨569, true, (20141/100000)⟩, ⟨15, true, (100131/1000000)⟩, ⟨14, true, (110721/500000)⟩, ⟨347, true, (3143/20000)⟩, ⟨148, true, (142283/1000000)⟩, ⟨489, true, (112253/1000000)⟩, ⟨248, true, (49137/500000)⟩, ⟨48, true, (31959/250000)⟩, ⟨389, true, (114647/500000)⟩, ⟨268, true, (7419/62500)⟩, ⟨246, true, (90727/500000)⟩, ⟨236, true, (11973/125000)⟩, ⟨279, true, (414831/1000000)⟩, ⟨38, true, (340847/1000000)⟩, ⟨13, true, (61051/200000)⟩, ⟨249, true, (734573/1000000)⟩, ⟨279, false, (542793/1000000)⟩, ⟨278, true, (192553/1000000)⟩, ⟨237, true, (11247/62500)⟩, ⟨267, true, (107213/1000000)⟩, ⟨17, true, (15237/100000)⟩, ⟨469, false, (299909/500000)⟩, ⟨16, true, (23851/200000)⟩, ⟨689, true, (116011/500000)⟩, ⟨137, false, (274193/500000)⟩, ⟨167, true, (4299/25000)⟩, ⟨146, true, (207261/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 41, 49, 50, 52, 53, 54, 55, 56, 57, 58, 63, 64, 67, 70, 71, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [18, 5, 73], ⟨245, true, (220149/500000)⟩⟩, ⟨.polynomial 109, [32, 21, 48], ⟨124, true, (482289/1000000)⟩⟩, ⟨.polynomial 45, [55, 35, 70], ⟨247, false, (368537/1000000)⟩⟩, ⟨.polynomial 110, [83, 23, 17], ⟨125, true, (364709/1000000)⟩⟩, ⟨.polynomial 46, [84, 83, 25], ⟨259, true, (38741/100000)⟩⟩, ⟨.polynomial 111, [25, 45, 51], ⟨127, true, (372747/1000000)⟩⟩, ⟨.polynomial 47, [26, 36, 10], ⟨128, true, (349821/1000000)⟩⟩, ⟨.polynomial 49, [37, 86, 51], ⟨289, true, (221863/500000)⟩⟩]
def state40 : List Endpoint := [⟨289, true, (221863/500000)⟩, ⟨128, true, (349821/1000000)⟩, ⟨127, true, (372747/1000000)⟩, ⟨259, true, (38741/100000)⟩, ⟨125, true, (364709/1000000)⟩, ⟨247, false, (368537/1000000)⟩, ⟨124, true, (482289/1000000)⟩, ⟨245, true, (220149/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [32, 83, 81], ⟨345, true, (6863/20000)⟩⟩, ⟨.polynomial 51, [33, 21, 77], ⟨349, true, (14359/31250)⟩⟩, ⟨.polynomial 112, [55, 22, 58], ⟨139, false, (42511/62500)⟩⟩, ⟨.polynomial 52, [84, 81, 18], ⟨145, true, (159417/500000)⟩⟩, ⟨.polynomial 53, [82, 61, 29], ⟨479, false, (119973/500000)⟩⟩, ⟨.polynomial 53, [83, 81, 30], ⟨149, true, (190091/500000)⟩⟩, ⟨.polynomial 98, [0, 56], ⟨169, true, (39317/250000)⟩⟩, ⟨.polynomial 113, [54, 12], ⟨234, true, (28781/250000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (28781/250000)⟩, ⟨169, true, (39317/250000)⟩, ⟨149, true, (190091/500000)⟩, ⟨479, false, (119973/500000)⟩, ⟨145, true, (159417/500000)⟩, ⟨139, false, (42511/62500)⟩, ⟨349, true, (14359/31250)⟩, ⟨345, true, (6863/20000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [4], ⟨134, false, (340583/500000)⟩⟩, ⟨.polynomial 56, [8], ⟨135, false, (13137/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 49, 33, 104, 52, 99, 95], ⟨368, true, (79089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 49, 101, 105, 42, 17, 44], ⟨146, true, (216327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 50, 102, 106, 30, 38, 89], ⟨467, true, (122153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 51, 103, 107, 62, 15, 40], ⟨167, true, (45329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 96, 65, 106, 50, 99, 47], ⟨468, true, (1639/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [82, 96, 29, 33, 58, 6, 5], ⟨137, false, (271749/500000)⟩⟩]
def state42 : List Endpoint := [⟨137, false, (271749/500000)⟩, ⟨468, true, (1639/15625)⟩, ⟨167, true, (45329/250000)⟩, ⟨467, true, (122153/1000000)⟩, ⟨146, true, (216327/1000000)⟩, ⟨368, true, (79089/500000)⟩, ⟨135, false, (13137/20000)⟩, ⟨134, false, (340583/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [81, 98, 44, 56, 23, 15, 12], ⟨456, true, (21217/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 99, 45, 57, 61, 15, 11], ⟨469, true, (110397/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 100, 46, 58, 59, 38, 43], ⟨679, true, (28443/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [84, 101, 47, 59, 19, 56, 35], ⟨689, true, (256929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [84, 41, 107, 60, 115, 63, 111], ⟨16, true, (119299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [82, 3, 108, 60, 82], ⟨246, false, (17089/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [83, 4, 109, 61, 25, 101], ⟨569, true, (102539/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [84, 99, 64, 49, 34, 89], ⟨47, false, (62423/200000)⟩⟩]
def state43 : List Endpoint := [⟨47, false, (62423/200000)⟩, ⟨569, true, (102539/500000)⟩, ⟨246, false, (17089/50000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨689, true, (256929/1000000)⟩, ⟨679, true, (28443/125000)⟩, ⟨469, true, (110397/250000)⟩, ⟨456, true, (21217/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [85, 100, 65, 50, 48, 18], ⟨179, true, (195439/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [70, 6, 112, 73, 72, 33], ⟨236, true, (48777/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [71, 7, 113, 74, 52, 70], ⟨246, true, (90927/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [72, 8, 114, 75, 73, 27], ⟨268, true, (30159/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [73, 9, 115, 76, 20, 60, 26], ⟨346, true, (190343/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [74, 10, 116, 77, 91, 107, 23], ⟨146, false, (461769/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [75, 11, 117, 78, 91, 25], ⟨469, false, (23769/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [90, 112, 114, 63, 74, 62, 61], ⟨17, true, (30827/200000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (30827/200000)⟩, ⟨469, false, (23769/40000)⟩, ⟨146, false, (461769/1000000)⟩, ⟨346, true, (190343/1000000)⟩, ⟨268, true, (30159/250000)⟩, ⟨246, true, (90927/500000)⟩, ⟨236, true, (48777/500000)⟩, ⟨179, true, (195439/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨17, true, (30827/200000)⟩, ⟨469, false, (23769/40000)⟩, ⟨146, false, (461769/1000000)⟩, ⟨346, true, (190343/1000000)⟩, ⟨268, true, (30159/250000)⟩, ⟨246, true, (90927/500000)⟩, ⟨236, true, (48777/500000)⟩, ⟨179, true, (195439/1000000)⟩, ⟨47, false, (62423/200000)⟩, ⟨569, true, (102539/500000)⟩, ⟨246, false, (17089/50000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨689, true, (256929/1000000)⟩, ⟨679, true, (28443/125000)⟩, ⟨456, true, (21217/62500)⟩, ⟨137, false, (271749/500000)⟩, ⟨468, true, (1639/15625)⟩, ⟨167, true, (45329/250000)⟩, ⟨467, true, (122153/1000000)⟩, ⟨146, true, (216327/1000000)⟩, ⟨368, true, (79089/500000)⟩, ⟨135, false, (13137/20000)⟩, ⟨134, false, (340583/500000)⟩, ⟨234, true, (28781/250000)⟩, ⟨169, true, (39317/250000)⟩, ⟨145, true, (159417/500000)⟩, ⟨139, false, (42511/62500)⟩, ⟨349, true, (14359/31250)⟩, ⟨289, true, (221863/500000)⟩, ⟨128, true, (349821/1000000)⟩, ⟨259, true, (38741/100000)⟩, ⟨125, true, (364709/1000000)⟩, ⟨124, true, (482289/1000000)⟩, ⟨239, true, (168899/500000)⟩, ⟨123, true, (141179/500000)⟩, ⟨39, true, (404607/1000000)⟩, ⟨168, true, (137543/1000000)⟩, ⟨257, true, (66371/500000)⟩, ⟨139, true, (239029/1000000)⟩, ⟨47, true, (26763/200000)⟩, ⟨29, true, (155149/1000000)⟩, ⟨379, true, (104669/500000)⟩, ⟨369, true, (74507/500000)⟩, ⟨46, true, (6807/62500)⟩, ⟨129, true, (18233/125000)⟩, ⟨126, true, (46787/500000)⟩, ⟨347, true, (3143/20000)⟩, ⟨489, true, (112253/1000000)⟩, ⟨248, true, (49137/500000)⟩, ⟨249, true, (734573/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 33, 35, 36, 38, 40, 41, 42, 44, 45, 49, 50, 51, 52, 53, 55, 56, 60, 64, 66, 67, 76, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [53, 74, 76, 46, 6, 5, 81], ⟨267, true, (108453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [54, 75, 77, 47, 34, 50, 31], ⟨279, true, (417309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [53, 9, 71, 73, 25, 36, 35], ⟨237, true, (91957/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [54, 10, 72, 74, 35, 52], ⟨247, true, (6709/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [55, 11, 73, 75, 52, 33, 32], ⟨278, true, (203601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [56, 12, 74, 76, 60, 49], ⟨279, false, (270701/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [57, 13, 75, 77, 85, 33], ⟨347, true, (79161/500000)⟩⟩, ⟨.polynomial 57, [6, 25], ⟨249, true, (46091/62500)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (46091/62500)⟩, ⟨347, true, (79161/500000)⟩, ⟨279, false, (270701/500000)⟩, ⟨278, true, (203601/1000000)⟩, ⟨247, true, (6709/31250)⟩, ⟨237, true, (91957/500000)⟩, ⟨279, true, (417309/1000000)⟩, ⟨267, true, (108453/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 114, [95, 51, 13], ⟨24, true, (191883/500000)⟩⟩, ⟨.polynomial 60, [94, 20, 84], ⟨13, true, (305299/1000000)⟩⟩, ⟨.polynomial 62, [95, 93, 30], ⟨38, true, (172089/500000)⟩⟩, ⟨.polynomial 99, [17, 91, 53], ⟨239, true, (21223/62500)⟩⟩, ⟨.polynomial 100, [17, 57, 31], ⟨124, true, (98351/200000)⟩⟩, ⟨.polynomial 64, [68, 11, 82], ⟨247, false, (366059/1000000)⟩⟩, ⟨.polynomial 65, [95, 94, 23], ⟨259, true, (195539/500000)⟩⟩, ⟨.polynomial 66, [60, 14, 32], ⟨127, true, (383343/1000000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (383343/1000000)⟩, ⟨259, true, (195539/500000)⟩, ⟨247, false, (366059/1000000)⟩, ⟨124, true, (98351/200000)⟩, ⟨239, true, (21223/62500)⟩, ⟨38, true, (172089/500000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨24, true, (191883/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 85, [61, 20, 52], ⟨128, true, (351753/1000000)⟩⟩, ⟨.polynomial 101, [16, 97, 30], ⟨279, true, (428997/1000000)⟩⟩, ⟨.polynomial 101, [12, 17, 98], ⟨679, false, (339949/1000000)⟩⟩, ⟨.polynomial 67, [23, 99, 31], ⟨289, true, (94113/200000)⟩⟩, ⟨.polynomial 1, [13, 96, 94], ⟨345, true, (172161/500000)⟩⟩, ⟨.polynomial 68, [14, 62, 90], ⟨349, true, (23033/50000)⟩⟩, ⟨.polynomial 2, [93, 91, 29], ⟨149, true, (381439/1000000)⟩⟩, ⟨.polynomial 115, [41, 92, 36], ⟨469, true, (442697/1000000)⟩⟩]
def state47 : List Endpoint := [⟨469, true, (442697/1000000)⟩, ⟨149, true, (381439/1000000)⟩, ⟨349, true, (23033/50000)⟩, ⟨345, true, (172161/500000)⟩, ⟨289, true, (94113/200000)⟩, ⟨679, false, (339949/1000000)⟩, ⟨279, true, (428997/1000000)⟩, ⟨128, true, (351753/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 6, [106, 16, 12, 72, 78], ⟨234, true, (116337/1000000)⟩⟩, ⟨.polynomial 102, [22, 105, 13, 24, 19], ⟨236, true, (99613/1000000)⟩⟩, ⟨.polynomial 70, [22, 106, 18, 25, 20], ⟨246, true, (46151/250000)⟩⟩, ⟨.polynomial 86, [26, 7, 107, 22, 21], ⟨268, true, (32309/250000)⟩⟩, ⟨.polynomial 9, [17, 6, 63, 106, 92], ⟨389, true, (59053/250000)⟩⟩, ⟨.polynomial 116, [20, 99, 68, 77, 15], ⟨48, true, (133423/1000000)⟩⟩, ⟨.polynomial 73, [5, 77, 22, 108, 82], ⟨248, true, (9893/100000)⟩⟩, ⟨.polynomial 13, [0, 103, 23, 104, 88], ⟨489, true, (11273/100000)⟩⟩]
def state48 : List Endpoint := [⟨489, true, (11273/100000)⟩, ⟨248, true, (9893/100000)⟩, ⟨48, true, (133423/1000000)⟩, ⟨389, true, (59053/250000)⟩, ⟨268, true, (32309/250000)⟩, ⟨246, true, (46151/250000)⟩, ⟨236, true, (99613/1000000)⟩, ⟨234, true, (116337/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 87, [19, 102, 1, 103, 18], ⟨148, true, (150067/1000000)⟩⟩, ⟨.polynomial 16, [112, 102, 11, 104, 84], ⟨347, true, (158529/1000000)⟩⟩, ⟨.polynomial 20, [24, 11, 118, 113, 60], ⟨14, true, (115541/500000)⟩⟩, ⟨.polynomial 21, [25, 103, 119, 112, 61], ⟨15, true, (101583/1000000)⟩⟩, ⟨.polynomial 74, [117, 12, 116, 50, 46], ⟨569, true, (212831/1000000)⟩⟩, ⟨.polynomial 103, [36, 61, 117, 54, 18], ⟨126, true, (3991/40000)⟩⟩, ⟨.polynomial 88, [22, 108, 33, 109, 24], ⟨178, true, (149117/1000000)⟩⟩, ⟨.polynomial 22, [23, 108, 21, 110, 89], ⟨247, true, (27683/125000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (27683/125000)⟩, ⟨178, true, (149117/1000000)⟩, ⟨126, true, (3991/40000)⟩, ⟨569, true, (212831/1000000)⟩, ⟨15, true, (101583/1000000)⟩, ⟨14, true, (115541/500000)⟩, ⟨347, true, (158529/1000000)⟩, ⟨148, true, (150067/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨247, true, (27683/125000)⟩, ⟨178, true, (149117/1000000)⟩, ⟨126, true, (3991/40000)⟩, ⟨569, true, (212831/1000000)⟩, ⟨15, true, (101583/1000000)⟩, ⟨14, true, (115541/500000)⟩, ⟨347, true, (158529/1000000)⟩, ⟨148, true, (150067/1000000)⟩, ⟨489, true, (11273/100000)⟩, ⟨248, true, (9893/100000)⟩, ⟨48, true, (133423/1000000)⟩, ⟨389, true, (59053/250000)⟩, ⟨268, true, (32309/250000)⟩, ⟨246, true, (46151/250000)⟩, ⟨236, true, (99613/1000000)⟩, ⟨234, true, (116337/1000000)⟩, ⟨469, true, (442697/1000000)⟩, ⟨149, true, (381439/1000000)⟩, ⟨349, true, (23033/50000)⟩, ⟨345, true, (172161/500000)⟩, ⟨289, true, (94113/200000)⟩, ⟨279, true, (428997/1000000)⟩, ⟨128, true, (351753/1000000)⟩, ⟨127, true, (383343/1000000)⟩, ⟨259, true, (195539/500000)⟩, ⟨247, false, (366059/1000000)⟩, ⟨239, true, (21223/62500)⟩, ⟨38, true, (172089/500000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨249, true, (46091/62500)⟩, ⟨279, false, (270701/500000)⟩, ⟨278, true, (203601/1000000)⟩, ⟨237, true, (91957/500000)⟩, ⟨267, true, (108453/1000000)⟩, ⟨17, true, (30827/200000)⟩, ⟨469, false, (23769/40000)⟩, ⟨146, false, (461769/1000000)⟩, ⟨346, true, (190343/1000000)⟩, ⟨47, false, (62423/200000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨689, true, (256929/1000000)⟩, ⟨456, true, (21217/62500)⟩, ⟨137, false, (271749/500000)⟩, ⟨468, true, (1639/15625)⟩, ⟨167, true, (45329/250000)⟩, ⟨146, true, (216327/1000000)⟩, ⟨368, true, (79089/500000)⟩, ⟨135, false, (13137/20000)⟩, ⟨134, false, (340583/500000)⟩, ⟨145, true, (159417/500000)⟩, ⟨125, true, (364709/1000000)⟩, ⟨39, true, (404607/1000000)⟩, ⟨257, true, (66371/500000)⟩, ⟨139, true, (239029/1000000)⟩, ⟨29, true, (155149/1000000)⟩, ⟨46, true, (6807/62500)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 34, 35, 37, 39, 40, 41, 42, 43, 48, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 65, 71, 75, 77, 78, 80, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 22, [23, 75, 21, 77, 25], ⟨179, true, (10319/50000)⟩⟩, ⟨.polynomial 22, [26, 57, 22, 78, 24], ⟨479, false, (27709/125000)⟩⟩, ⟨.polynomial 23, [56, 19, 92, 31, 68], ⟨129, true, (152291/1000000)⟩⟩, ⟨.polynomial 75, [22, 42, 52, 94, 86, 58, 51], ⟨56, true, (43453/250000)⟩⟩, ⟨.polynomial 90, [21, 95, 57, 59, 22, 43, 52], ⟨69, true, (5343/31250)⟩⟩, ⟨.polynomial 92, [48, 59, 94, 34, 15, 91, 65], ⟨46, true, (110987/1000000)⟩⟩, ⟨.polynomial 104, [55, 92, 51, 30, 47, 3, 67], ⟨156, true, (94681/500000)⟩⟩, ⟨.polynomial 32, [24, 21, 4, 44, 36, 88, 69], ⟨369, true, (7739/50000)⟩⟩]
def state50 : List Endpoint := [⟨369, true, (7739/50000)⟩, ⟨156, true, (94681/500000)⟩, ⟨46, true, (110987/1000000)⟩, ⟨69, true, (5343/31250)⟩, ⟨56, true, (43453/250000)⟩, ⟨129, true, (152291/1000000)⟩, ⟨479, false, (27709/125000)⟩, ⟨179, true, (10319/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [86, 40, 32, 14, 37, 90, 71], ⟨379, true, (42807/200000)⟩⟩, ⟨.polynomial 105, [103, 25, 6, 3, 99, 22, 45], ⟨29, true, (162941/1000000)⟩⟩, ⟨.polynomial 34, [102, 87, 14, 16, 38, 90, 57], ⟨47, true, (67459/500000)⟩⟩, ⟨.polynomial 106, [39, 86, 101, 17, 62, 88, 49], ⟨139, true, (51753/200000)⟩⟩, ⟨.polynomial 35, [34, 87, 32, 89, 9, 88, 37], ⟨189, true, (123803/500000)⟩⟩, ⟨.polynomial 95, [63, 88, 36, 91, 65, 30, 74], ⟨157, true, (137159/1000000)⟩⟩, ⟨.polynomial 117, [29, 17, 32, 101, 40, 55, 75], ⟨356, true, (104337/500000)⟩⟩, ⟨.polynomial 118, [24, 18, 23, 102, 35, 56, 76], ⟨568, true, (218267/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (218267/1000000)⟩, ⟨356, true, (104337/500000)⟩, ⟨157, true, (137159/1000000)⟩, ⟨189, true, (123803/500000)⟩, ⟨139, true, (51753/200000)⟩, ⟨47, true, (67459/500000)⟩, ⟨29, true, (162941/1000000)⟩, ⟨379, true, (42807/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 37, [31, 89, 45, 98, 42, 96, 74], ⟨257, true, (134483/1000000)⟩⟩, ⟨.polynomial 39, [100, 106, 21, 63, 45, 1, 86], ⟨168, true, (28233/200000)⟩⟩, ⟨.polynomial 96, [111, 12, 31], ⟨24, true, (388591/1000000)⟩⟩, ⟨.polynomial 119, [110, 15, 4], ⟨35, true, (237743/500000)⟩⟩, ⟨.polynomial 41, [111, 15, 12], ⟨39, true, (104689/250000)⟩⟩, ⟨.polynomial 108, [35, 23, 102], ⟨123, true, (73097/250000)⟩⟩, ⟨.polynomial 43, [36, 108, 14], ⟨239, true, (347393/1000000)⟩⟩, ⟨.polynomial 44, [23, 6, 103], ⟨245, true, (448947/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (448947/1000000)⟩, ⟨239, true, (347393/1000000)⟩, ⟨123, true, (73097/250000)⟩, ⟨39, true, (104689/250000)⟩, ⟨35, true, (237743/500000)⟩, ⟨24, true, (388591/1000000)⟩, ⟨168, true, (28233/200000)⟩, ⟨257, true, (134483/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨245, true, (448947/1000000)⟩, ⟨239, true, (347393/1000000)⟩, ⟨123, true, (73097/250000)⟩, ⟨39, true, (104689/250000)⟩, ⟨35, true, (237743/500000)⟩, ⟨24, true, (388591/1000000)⟩, ⟨168, true, (28233/200000)⟩, ⟨257, true, (134483/1000000)⟩, ⟨157, true, (137159/1000000)⟩, ⟨189, true, (123803/500000)⟩, ⟨139, true, (51753/200000)⟩, ⟨47, true, (67459/500000)⟩, ⟨29, true, (162941/1000000)⟩, ⟨379, true, (42807/200000)⟩, ⟨369, true, (7739/50000)⟩, ⟨156, true, (94681/500000)⟩, ⟨46, true, (110987/1000000)⟩, ⟨129, true, (152291/1000000)⟩, ⟨479, false, (27709/125000)⟩, ⟨179, true, (10319/50000)⟩, ⟨247, true, (27683/125000)⟩, ⟨178, true, (149117/1000000)⟩, ⟨126, true, (3991/40000)⟩, ⟨569, true, (212831/1000000)⟩, ⟨14, true, (115541/500000)⟩, ⟨347, true, (158529/1000000)⟩, ⟨148, true, (150067/1000000)⟩, ⟨489, true, (11273/100000)⟩, ⟨248, true, (9893/100000)⟩, ⟨48, true, (133423/1000000)⟩, ⟨389, true, (59053/250000)⟩, ⟨268, true, (32309/250000)⟩, ⟨246, true, (46151/250000)⟩, ⟨236, true, (99613/1000000)⟩, ⟨279, true, (428997/1000000)⟩, ⟨38, true, (172089/500000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨279, false, (270701/500000)⟩, ⟨278, true, (203601/1000000)⟩, ⟨237, true, (91957/500000)⟩, ⟨267, true, (108453/1000000)⟩, ⟨17, true, (30827/200000)⟩, ⟨469, false, (23769/40000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨689, true, (256929/1000000)⟩, ⟨137, false, (271749/500000)⟩, ⟨167, true, (45329/250000)⟩, ⟨146, true, (216327/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 45, 51, 52, 54, 55, 56, 57, 58, 59, 63, 64, 66, 68, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 109, [32, 22, 47], ⟨124, true, (250353/500000)⟩⟩, ⟨.polynomial 45, [54, 35, 67], ⟨247, false, (354371/1000000)⟩⟩, ⟨.polynomial 45, [22, 36, 68], ⟨249, true, (743461/1000000)⟩⟩, ⟨.polynomial 110, [81, 25, 18], ⟨125, true, (382137/1000000)⟩⟩, ⟨.polynomial 46, [82, 81, 27], ⟨259, true, (398831/1000000)⟩⟩, ⟨.polynomial 111, [27, 45, 51], ⟨127, true, (48693/125000)⟩⟩, ⟨.polynomial 47, [28, 37, 12], ⟨128, true, (5784/15625)⟩⟩, ⟨.polynomial 49, [38, 84, 51], ⟨289, true, (95833/200000)⟩⟩]
def state53 : List Endpoint := [⟨289, true, (95833/200000)⟩, ⟨128, true, (5784/15625)⟩, ⟨127, true, (48693/125000)⟩, ⟨259, true, (398831/1000000)⟩, ⟨125, true, (382137/1000000)⟩, ⟨249, true, (743461/1000000)⟩, ⟨247, false, (354371/1000000)⟩, ⟨124, true, (250353/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [33, 81, 79], ⟨345, true, (344529/1000000)⟩⟩, ⟨.polynomial 51, [34, 22, 75], ⟨349, true, (116391/250000)⟩⟩, ⟨.polynomial 112, [55, 23, 58], ⟨139, false, (670591/1000000)⟩⟩, ⟨.polynomial 52, [82, 79, 19], ⟨145, true, (323159/1000000)⟩⟩, ⟨.polynomial 53, [80, 78, 31], ⟨149, true, (19619/50000)⟩⟩, ⟨.polynomial 98, [0, 55], ⟨169, true, (8223/50000)⟩⟩, ⟨.polynomial 113, [53, 12], ⟨234, true, (24041/200000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (676841/1000000)⟩⟩]
def state54 : List Endpoint := [⟨134, false, (676841/1000000)⟩, ⟨234, true, (24041/200000)⟩, ⟨169, true, (8223/50000)⟩, ⟨149, true, (19619/50000)⟩, ⟨145, true, (323159/1000000)⟩, ⟨139, false, (670591/1000000)⟩, ⟨349, true, (116391/250000)⟩, ⟨345, true, (344529/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 56, [7], ⟨135, false, (655471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 49, 33, 100, 52, 96, 92], ⟨368, true, (801/5000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 49, 98, 101, 42, 17, 44], ⟨146, true, (113917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 50, 99, 102, 30, 39, 86], ⟨467, true, (62173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [82, 51, 100, 103, 61, 14, 41], ⟨167, true, (190651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 93, 64, 103, 50, 96, 47], ⟨468, true, (106787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [79, 94, 44, 55, 22, 13, 10], ⟨456, true, (344191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [80, 95, 45, 56, 20, 13, 10], ⟨469, true, (453137/1000000)⟩⟩]
def state55 : List Endpoint := [⟨469, true, (453137/1000000)⟩, ⟨456, true, (344191/1000000)⟩, ⟨468, true, (106787/1000000)⟩, ⟨167, true, (190651/1000000)⟩, ⟨467, true, (62173/500000)⟩, ⟨146, true, (113917/500000)⟩, ⟨368, true, (801/5000)⟩, ⟨135, false, (655471/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 96, 46, 57, 58, 37, 43], ⟨679, true, (9561/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 97, 47, 58, 17, 55, 34], ⟨689, true, (136149/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [82, 40, 103, 59, 110, 62, 107], ⟨16, true, (23861/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [82, 98, 34, 47, 29, 11, 10], ⟨137, false, (539347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [81, 4, 105, 60, 81], ⟨246, false, (330231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [82, 5, 106, 61, 24, 98], ⟨569, true, (216089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [83, 96, 64, 50, 35, 88], ⟨47, false, (149/500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [84, 97, 65, 51, 115, 55, 112], ⟨17, true, (160593/1000000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (160593/1000000)⟩, ⟨47, false, (149/500)⟩, ⟨569, true, (216089/1000000)⟩, ⟨246, false, (330231/1000000)⟩, ⟨137, false, (539347/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨689, true, (136149/500000)⟩, ⟨679, true, (9561/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [85, 98, 66, 52, 49, 19], ⟨179, true, (208237/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [70, 8, 110, 73, 72, 34], ⟨236, true, (101181/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [71, 9, 111, 74, 54, 31], ⟨246, true, (186971/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [72, 10, 112, 75, 73, 27], ⟨268, true, (130959/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [73, 11, 113, 76, 21, 61, 26], ⟨346, true, (19597/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [74, 12, 114, 77, 91, 105, 24], ⟨146, false, (56923/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [75, 13, 115, 78, 91, 56], ⟨469, false, (294177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [90, 110, 112, 64, 5, 4, 117], ⟨267, true, (109899/1000000)⟩⟩]
def state57 : List Endpoint := [⟨267, true, (109899/1000000)⟩, ⟨469, false, (294177/500000)⟩, ⟨146, false, (56923/125000)⟩, ⟨346, true, (19597/100000)⟩, ⟨268, true, (130959/1000000)⟩, ⟨246, true, (186971/1000000)⟩, ⟨236, true, (101181/1000000)⟩, ⟨179, true, (208237/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨267, true, (109899/1000000)⟩, ⟨469, false, (294177/500000)⟩, ⟨146, false, (56923/125000)⟩, ⟨346, true, (19597/100000)⟩, ⟨268, true, (130959/1000000)⟩, ⟨246, true, (186971/1000000)⟩, ⟨236, true, (101181/1000000)⟩, ⟨179, true, (208237/1000000)⟩, ⟨17, true, (160593/1000000)⟩, ⟨47, false, (149/500)⟩, ⟨569, true, (216089/1000000)⟩, ⟨246, false, (330231/1000000)⟩, ⟨137, false, (539347/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨689, true, (136149/500000)⟩, ⟨679, true, (9561/40000)⟩, ⟨456, true, (344191/1000000)⟩, ⟨468, true, (106787/1000000)⟩, ⟨167, true, (190651/1000000)⟩, ⟨467, true, (62173/500000)⟩, ⟨146, true, (113917/500000)⟩, ⟨368, true, (801/5000)⟩, ⟨135, false, (655471/1000000)⟩, ⟨134, false, (676841/1000000)⟩, ⟨234, true, (24041/200000)⟩, ⟨169, true, (8223/50000)⟩, ⟨145, true, (323159/1000000)⟩, ⟨139, false, (670591/1000000)⟩, ⟨349, true, (116391/250000)⟩, ⟨289, true, (95833/200000)⟩, ⟨128, true, (5784/15625)⟩, ⟨125, true, (382137/1000000)⟩, ⟨249, true, (743461/1000000)⟩, ⟨247, false, (354371/1000000)⟩, ⟨239, true, (347393/1000000)⟩, ⟨123, true, (73097/250000)⟩, ⟨39, true, (104689/250000)⟩, ⟨35, true, (237743/500000)⟩, ⟨168, true, (28233/200000)⟩, ⟨257, true, (134483/1000000)⟩, ⟨139, true, (51753/200000)⟩, ⟨47, true, (67459/500000)⟩, ⟨29, true, (162941/1000000)⟩, ⟨379, true, (42807/200000)⟩, ⟨369, true, (7739/50000)⟩, ⟨46, true, (110987/1000000)⟩, ⟨129, true, (152291/1000000)⟩, ⟨247, true, (27683/125000)⟩, ⟨126, true, (3991/40000)⟩, ⟨489, true, (11273/100000)⟩, ⟨248, true, (9893/100000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 36, 37, 38, 41, 42, 43, 44, 46, 47, 50, 51, 52, 53, 54, 56, 57, 60, 62, 67, 68, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [52, 7, 68, 70, 24, 35, 34], ⟨237, true, (38133/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [53, 8, 69, 71, 51, 31, 30], ⟨278, true, (213869/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [54, 9, 70, 72, 58, 48], ⟨279, false, (540269/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 10, 71, 73, 81, 31], ⟨347, true, (79697/500000)⟩⟩, ⟨.polynomial 114, [89, 49, 9], ⟨24, true, (195479/500000)⟩⟩, ⟨.polynomial 60, [89, 18, 79], ⟨13, true, (61061/200000)⟩⟩, ⟨.polynomial 62, [90, 88, 27], ⟨38, true, (1731/5000)⟩⟩, ⟨.polynomial 99, [13, 86, 51], ⟨239, true, (348961/1000000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (348961/1000000)⟩, ⟨38, true, (1731/5000)⟩, ⟨13, true, (61061/200000)⟩, ⟨24, true, (195479/500000)⟩, ⟨347, true, (79697/500000)⟩, ⟨279, false, (540269/1000000)⟩, ⟨278, true, (213869/1000000)⟩, ⟨237, true, (38133/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 100, [13, 56, 28], ⟨124, true, (25729/50000)⟩⟩, ⟨.polynomial 65, [89, 88, 19], ⟨259, true, (402089/1000000)⟩⟩, ⟨.polynomial 66, [58, 10, 28], ⟨127, true, (16013/40000)⟩⟩, ⟨.polynomial 85, [59, 15, 49], ⟨128, true, (371899/1000000)⟩⟩, ⟨.polynomial 101, [12, 91, 27], ⟨279, true, (110481/250000)⟩⟩, ⟨.polynomial 101, [10, 13, 92], ⟨679, false, (33737/100000)⟩⟩, ⟨.polynomial 67, [18, 93, 28], ⟨289, true, (496257/1000000)⟩⟩, ⟨.polynomial 1, [11, 90, 88], ⟨345, true, (172697/500000)⟩⟩]
def state59 : List Endpoint := [⟨345, true, (172697/500000)⟩, ⟨289, true, (496257/1000000)⟩, ⟨679, false, (33737/100000)⟩, ⟨279, true, (110481/250000)⟩, ⟨128, true, (371899/1000000)⟩, ⟨127, true, (16013/40000)⟩, ⟨259, true, (402089/1000000)⟩, ⟨124, true, (25729/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 68, [12, 59, 84], ⟨349, true, (466429/1000000)⟩⟩, ⟨.polynomial 2, [87, 85, 24], ⟨149, true, (394237/1000000)⟩⟩, ⟨.polynomial 115, [37, 86, 33], ⟨469, true, (456371/1000000)⟩⟩, ⟨.polynomial 102, [18, 98, 11, 19, 16], ⟨236, true, (25951/250000)⟩⟩, ⟨.polynomial 70, [67, 99, 52, 20, 17], ⟨246, true, (189353/1000000)⟩⟩, ⟨.polynomial 86, [21, 6, 100, 19, 18], ⟨268, true, (861/6250)⟩⟩, ⟨.polynomial 9, [15, 5, 58, 99, 85], ⟨389, true, (241323/1000000)⟩⟩, ⟨.polynomial 116, [18, 92, 64, 73, 56], ⟨48, true, (70133/500000)⟩⟩]
def state60 : List Endpoint := [⟨48, true, (70133/500000)⟩, ⟨389, true, (241323/1000000)⟩, ⟨268, true, (861/6250)⟩, ⟨246, true, (189353/1000000)⟩, ⟨236, true, (25951/250000)⟩, ⟨469, true, (456371/1000000)⟩, ⟨149, true, (394237/1000000)⟩, ⟨349, true, (466429/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 73, [48, 73, 56, 101, 77], ⟨248, true, (100203/1000000)⟩⟩, ⟨.polynomial 87, [16, 94, 0, 95, 58], ⟨148, true, (161341/1000000)⟩⟩, ⟨.polynomial 16, [104, 94, 9, 96, 78], ⟨347, true, (159547/1000000)⟩⟩, ⟨.polynomial 20, [21, 9, 110, 105, 54], ⟨14, true, (48043/200000)⟩⟩, ⟨.polynomial 21, [22, 95, 111, 104, 55], ⟨15, true, (25759/250000)⟩⟩, ⟨.polynomial 74, [109, 10, 108, 45, 40], ⟨569, true, (45091/200000)⟩⟩, ⟨.polynomial 103, [30, 55, 109, 48, 16], ⟨126, true, (6633/62500)⟩⟩, ⟨.polynomial 120, [34, 56, 105, 12, 33], ⟨369, true, (6559/40000)⟩⟩]
def state61 : List Endpoint := [⟨369, true, (6559/40000)⟩, ⟨126, true, (6633/62500)⟩, ⟨569, true, (45091/200000)⟩, ⟨15, true, (25759/250000)⟩, ⟨14, true, (48043/200000)⟩, ⟨347, true, (159547/1000000)⟩, ⟨148, true, (161341/1000000)⟩, ⟨248, true, (100203/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 88, [21, 101, 30, 102, 65], ⟨178, true, (161187/1000000)⟩⟩, ⟨.polynomial 22, [22, 101, 20, 103, 84], ⟨247, true, (114809/500000)⟩⟩, ⟨.polynomial 22, [23, 102, 21, 104, 67], ⟨179, true, (221037/1000000)⟩⟩, ⟨.polynomial 22, [68, 86, 22, 105, 24], ⟨479, false, (99653/500000)⟩⟩, ⟨.polynomial 23, [78, 18, 119, 68, 96], ⟨129, true, (31797/200000)⟩⟩, ⟨.polynomial 75, [21, 50, 63, 121, 113, 82, 60], ⟨56, true, (3541/20000)⟩⟩, ⟨.polynomial 90, [20, 122, 78, 83, 21, 51, 61], ⟨69, true, (178817/1000000)⟩⟩, ⟨.polynomial 92, [56, 81, 121, 71, 15, 118, 94], ⟨46, true, (22727/200000)⟩⟩]
def state62 : List Endpoint := [⟨46, true, (22727/200000)⟩, ⟨69, true, (178817/1000000)⟩, ⟨56, true, (3541/20000)⟩, ⟨129, true, (31797/200000)⟩, ⟨479, false, (99653/500000)⟩, ⟨179, true, (221037/1000000)⟩, ⟨247, true, (114809/500000)⟩, ⟨178, true, (161187/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨46, true, (22727/200000)⟩, ⟨69, true, (178817/1000000)⟩, ⟨56, true, (3541/20000)⟩, ⟨129, true, (31797/200000)⟩, ⟨479, false, (99653/500000)⟩, ⟨179, true, (221037/1000000)⟩, ⟨247, true, (114809/500000)⟩, ⟨178, true, (161187/1000000)⟩, ⟨369, true, (6559/40000)⟩, ⟨126, true, (6633/62500)⟩, ⟨569, true, (45091/200000)⟩, ⟨15, true, (25759/250000)⟩, ⟨14, true, (48043/200000)⟩, ⟨347, true, (159547/1000000)⟩, ⟨148, true, (161341/1000000)⟩, ⟨248, true, (100203/1000000)⟩, ⟨48, true, (70133/500000)⟩, ⟨389, true, (241323/1000000)⟩, ⟨268, true, (861/6250)⟩, ⟨246, true, (189353/1000000)⟩, ⟨236, true, (25951/250000)⟩, ⟨469, true, (456371/1000000)⟩, ⟨149, true, (394237/1000000)⟩, ⟨349, true, (466429/1000000)⟩, ⟨289, true, (496257/1000000)⟩, ⟨279, true, (110481/250000)⟩, ⟨128, true, (371899/1000000)⟩, ⟨127, true, (16013/40000)⟩, ⟨259, true, (402089/1000000)⟩, ⟨239, true, (348961/1000000)⟩, ⟨38, true, (1731/5000)⟩, ⟨13, true, (61061/200000)⟩, ⟨279, false, (540269/1000000)⟩, ⟨278, true, (213869/1000000)⟩, ⟨237, true, (38133/200000)⟩, ⟨267, true, (109899/1000000)⟩, ⟨469, false, (294177/500000)⟩, ⟨146, false, (56923/125000)⟩, ⟨17, true, (160593/1000000)⟩, ⟨47, false, (149/500)⟩, ⟨137, false, (539347/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨689, true, (136149/500000)⟩, ⟨456, true, (344191/1000000)⟩, ⟨167, true, (190651/1000000)⟩, ⟨146, true, (113917/500000)⟩, ⟨368, true, (801/5000)⟩, ⟨135, false, (655471/1000000)⟩, ⟨234, true, (24041/200000)⟩, ⟨125, true, (382137/1000000)⟩, ⟨249, true, (743461/1000000)⟩, ⟨247, false, (354371/1000000)⟩, ⟨39, true, (104689/250000)⟩, ⟨35, true, (237743/500000)⟩, ⟨257, true, (134483/1000000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨349, false, (16505007781/20000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 42, 48, 49, 52, 53, 54, 56, 58, 60, 61, 62, 64, 71, 72, 73, 76, 77, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 33, [75, 34, 28, 13, 50, 79, 62], ⟨379, true, (218877/1000000)⟩⟩, ⟨.polynomial 105, [91, 22, 4, 1, 88, 20, 38], ⟨29, true, (21443/125000)⟩⟩, ⟨.polynomial 34, [55, 76, 13, 15, 33, 79, 49], ⟨47, true, (6793/50000)⟩⟩, ⟨.polynomial 106, [34, 75, 90, 16, 55, 77, 42], ⟨139, true, (68939/250000)⟩⟩, ⟨.polynomial 35, [30, 76, 28, 78, 7, 77, 55], ⟨189, true, (269559/1000000)⟩⟩, ⟨.polynomial 95, [54, 77, 32, 80, 59, 27, 65], ⟨157, true, (35883/250000)⟩⟩, ⟨.polynomial 117, [54, 16, 29, 90, 35, 49, 66], ⟨356, true, (108737/500000)⟩⟩, ⟨.polynomial 37, [55, 77, 57, 86, 36, 84, 64], ⟨257, true, (68327/500000)⟩⟩]
def state63 : List Endpoint := [⟨257, true, (68327/500000)⟩, ⟨356, true, (108737/500000)⟩, ⟨157, true, (35883/250000)⟩, ⟨189, true, (269559/1000000)⟩, ⟨139, true, (68939/250000)⟩, ⟨47, true, (6793/50000)⟩, ⟨29, true, (21443/125000)⟩, ⟨379, true, (218877/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 121, [39, 50, 4, 94, 95, 54, 73], ⟨168, true, (37093/250000)⟩⟩, ⟨.polynomial 96, [98, 9, 28], ⟨24, true, (98997/250000)⟩⟩, ⟨.polynomial 119, [98, 12, 3], ⟨35, true, (121881/250000)⟩⟩, ⟨.polynomial 41, [99, 12, 19], ⟨39, true, (27237/62500)⟩⟩, ⟨.polynomial 108, [32, 21, 90], ⟨123, true, (75733/250000)⟩⟩, ⟨.polynomial 43, [33, 96, 21], ⟨239, true, (360779/1000000)⟩⟩, ⟨.polynomial 44, [20, 6, 91], ⟨245, true, (57409/125000)⟩⟩, ⟨.polynomial 109, [34, 24, 60], ⟨124, true, (104663/200000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (104663/200000)⟩, ⟨245, true, (57409/125000)⟩, ⟨239, true, (360779/1000000)⟩, ⟨123, true, (75733/250000)⟩, ⟨39, true, (27237/62500)⟩, ⟨35, true, (121881/250000)⟩, ⟨24, true, (98997/250000)⟩, ⟨168, true, (37093/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [76, 41, 88], ⟨247, false, (85361/250000)⟩⟩, ⟨.polynomial 45, [23, 42, 89], ⟨249, true, (382271/500000)⟩⟩, ⟨.polynomial 46, [102, 101, 28], ⟨259, true, (82291/200000)⟩⟩, ⟨.polynomial 111, [28, 54, 63], ⟨127, true, (203339/500000)⟩⟩, ⟨.polynomial 47, [29, 38, 11], ⟨128, true, (19613/50000)⟩⟩, ⟨.polynomial 49, [39, 104, 63], ⟨289, true, (251529/500000)⟩⟩, ⟨.polynomial 50, [35, 101, 99], ⟨345, true, (345547/1000000)⟩⟩, ⟨.polynomial 51, [36, 22, 95], ⟨349, true, (7366/15625)⟩⟩]
def state65 : List Endpoint := [⟨349, true, (7366/15625)⟩, ⟨345, true, (345547/1000000)⟩, ⟨289, true, (251529/500000)⟩, ⟨128, true, (19613/50000)⟩, ⟨127, true, (203339/500000)⟩, ⟨259, true, (82291/200000)⟩, ⟨249, true, (382271/500000)⟩, ⟨247, false, (85361/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 112, [64, 23, 79], ⟨139, false, (330799/500000)⟩⟩, ⟨.polynomial 52, [102, 99, 19], ⟨145, true, (82383/250000)⟩⟩, ⟨.polynomial 53, [100, 98, 31], ⟨149, true, (407037/1000000)⟩⟩, ⟨.polynomial 98, [0, 63], ⟨169, true, (172939/1000000)⟩⟩, ⟨.polynomial 113, [62, 11], ⟨234, true, (127027/1000000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (167617/250000)⟩⟩, ⟨.polynomial 56, [7], ⟨135, false, (654453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [100, 50, 31, 120, 61, 116, 112], ⟨368, true, (40621/250000)⟩⟩]
def state66 : List Endpoint := [⟨368, true, (40621/250000)⟩, ⟨135, false, (654453/1000000)⟩, ⟨134, false, (167617/250000)⟩, ⟨234, true, (127027/1000000)⟩, ⟨169, true, (172939/1000000)⟩, ⟨149, true, (407037/1000000)⟩, ⟨145, true, (82383/250000)⟩, ⟨139, false, (330799/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨368, true, (40621/250000)⟩, ⟨135, false, (654453/1000000)⟩, ⟨134, false, (167617/250000)⟩, ⟨234, true, (127027/1000000)⟩, ⟨169, true, (172939/1000000)⟩, ⟨149, true, (407037/1000000)⟩, ⟨145, true, (82383/250000)⟩, ⟨139, false, (330799/500000)⟩, ⟨349, true, (7366/15625)⟩, ⟨345, true, (345547/1000000)⟩, ⟨289, true, (251529/500000)⟩, ⟨128, true, (19613/50000)⟩, ⟨127, true, (203339/500000)⟩, ⟨259, true, (82291/200000)⟩, ⟨249, true, (382271/500000)⟩, ⟨124, true, (104663/200000)⟩, ⟨245, true, (57409/125000)⟩, ⟨239, true, (360779/1000000)⟩, ⟨123, true, (75733/250000)⟩, ⟨39, true, (27237/62500)⟩, ⟨35, true, (121881/250000)⟩, ⟨24, true, (98997/250000)⟩, ⟨168, true, (37093/250000)⟩, ⟨257, true, (68327/500000)⟩, ⟨189, true, (269559/1000000)⟩, ⟨139, true, (68939/250000)⟩, ⟨47, true, (6793/50000)⟩, ⟨29, true, (21443/125000)⟩, ⟨379, true, (218877/1000000)⟩, ⟨46, true, (22727/200000)⟩, ⟨69, true, (178817/1000000)⟩, ⟨129, true, (31797/200000)⟩, ⟨479, false, (99653/500000)⟩, ⟨179, true, (221037/1000000)⟩, ⟨247, true, (114809/500000)⟩, ⟨178, true, (161187/1000000)⟩, ⟨369, true, (6559/40000)⟩, ⟨126, true, (6633/62500)⟩, ⟨14, true, (48043/200000)⟩, ⟨347, true, (159547/1000000)⟩, ⟨148, true, (161341/1000000)⟩, ⟨248, true, (100203/1000000)⟩, ⟨48, true, (70133/500000)⟩, ⟨389, true, (241323/1000000)⟩, ⟨268, true, (861/6250)⟩, ⟨246, true, (189353/1000000)⟩, ⟨236, true, (25951/250000)⟩, ⟨279, true, (110481/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨279, false, (540269/1000000)⟩, ⟨278, true, (213869/1000000)⟩, ⟨237, true, (38133/200000)⟩, ⟨267, true, (109899/1000000)⟩, ⟨17, true, (160593/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 57, 63, 64, 65, 66, 67, 70, 73, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 44, 82, 85, 38, 15, 40], ⟨146, true, (9669/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 45, 83, 86, 27, 35, 71], ⟨467, true, (63297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 46, 84, 87, 55, 14, 37], ⟨167, true, (101003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 78, 57, 87, 45, 81, 43], ⟨468, true, (2187/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 79, 41, 50, 20, 13, 10], ⟨456, true, (70093/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 80, 42, 51, 19, 13, 10], ⟨469, true, (46799/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 81, 43, 52, 53, 34, 39], ⟨679, true, (250763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 82, 44, 53, 17, 50, 31], ⟨689, true, (282797/1000000)⟩⟩]
def state67 : List Endpoint := [⟨689, true, (282797/1000000)⟩, ⟨679, true, (250763/1000000)⟩, ⟨469, true, (46799/100000)⟩, ⟨456, true, (70093/200000)⟩, ⟨468, true, (2187/20000)⟩, ⟨167, true, (101003/500000)⟩, ⟨467, true, (63297/500000)⟩, ⟨146, true, (9669/40000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [69, 82, 31, 42, 26, 10, 9], ⟨137, false, (266971/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [68, 3, 89, 54, 68], ⟨246, false, (157689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [69, 4, 90, 55, 23, 82], ⟨569, true, (22959/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [70, 80, 58, 45, 32, 74], ⟨47, false, (7121/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [71, 81, 59, 46, 98, 50, 95], ⟨17, true, (33447/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [72, 82, 60, 47, 44, 18], ⟨179, true, (222127/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [63, 7, 94, 66, 65, 31], ⟨236, true, (3319/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [64, 8, 95, 67, 49, 29], ⟨246, true, (39009/200000)⟩⟩]
def state68 : List Endpoint := [⟨246, true, (39009/200000)⟩, ⟨236, true, (3319/31250)⟩, ⟨179, true, (222127/1000000)⟩, ⟨17, true, (33447/200000)⟩, ⟨47, false, (7121/25000)⟩, ⟨569, true, (22959/100000)⟩, ⟨246, false, (157689/500000)⟩, ⟨137, false, (266971/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [65, 9, 96, 68, 66, 26], ⟨268, true, (17393/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [66, 10, 97, 69, 20, 56, 25], ⟨346, true, (5067/25000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [67, 11, 98, 70, 78, 89, 23], ⟨146, false, (448127/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [68, 12, 99, 71, 78, 51], ⟨469, false, (116311/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [77, 94, 96, 59, 5, 4, 101], ⟨267, true, (112067/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [78, 95, 97, 60, 38, 35, 34], ⟨279, true, (441959/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [78, 8, 91, 93, 51, 76, 52], ⟨67, true, (25227/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [79, 9, 92, 94, 26, 41, 40], ⟨237, true, (199301/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (199301/1000000)⟩, ⟨67, true, (25227/200000)⟩, ⟨279, true, (441959/1000000)⟩, ⟨267, true, (112067/1000000)⟩, ⟨469, false, (116311/200000)⟩, ⟨146, false, (448127/1000000)⟩, ⟨346, true, (5067/25000)⟩, ⟨268, true, (17393/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [80, 10, 93, 95, 65, 35, 34], ⟨278, true, (55701/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [81, 11, 94, 96, 84, 56], ⟨279, false, (33693/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [82, 12, 95, 97, 105, 34], ⟨347, true, (40107/250000)⟩⟩, ⟨.polynomial 114, [112, 56, 11], ⟨24, true, (5021/12500)⟩⟩, ⟨.polynomial 62, [112, 110, 28], ⟨38, true, (87121/250000)⟩⟩, ⟨.polynomial 122, [14, 66, 104], ⟨123, true, (38167/125000)⟩⟩, ⟨.polynomial 99, [15, 110, 66], ⟨239, true, (363183/1000000)⟩⟩, ⟨.polynomial 100, [15, 68, 30], ⟨124, true, (271449/500000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (271449/500000)⟩, ⟨239, true, (363183/1000000)⟩, ⟨123, true, (38167/125000)⟩, ⟨38, true, (87121/250000)⟩, ⟨24, true, (5021/12500)⟩, ⟨347, true, (40107/250000)⟩, ⟨279, false, (33693/62500)⟩, ⟨278, true, (55701/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨124, true, (271449/500000)⟩, ⟨239, true, (363183/1000000)⟩, ⟨123, true, (38167/125000)⟩, ⟨38, true, (87121/250000)⟩, ⟨24, true, (5021/12500)⟩, ⟨347, true, (40107/250000)⟩, ⟨279, false, (33693/62500)⟩, ⟨278, true, (55701/250000)⟩, ⟨237, true, (199301/1000000)⟩, ⟨67, true, (25227/200000)⟩, ⟨279, true, (441959/1000000)⟩, ⟨267, true, (112067/1000000)⟩, ⟨469, false, (116311/200000)⟩, ⟨146, false, (448127/1000000)⟩, ⟨346, true, (5067/25000)⟩, ⟨268, true, (17393/125000)⟩, ⟨179, true, (222127/1000000)⟩, ⟨17, true, (33447/200000)⟩, ⟨47, false, (7121/25000)⟩, ⟨569, true, (22959/100000)⟩, ⟨246, false, (157689/500000)⟩, ⟨137, false, (266971/500000)⟩, ⟨689, true, (282797/1000000)⟩, ⟨679, true, (250763/1000000)⟩, ⟨456, true, (70093/200000)⟩, ⟨468, true, (2187/20000)⟩, ⟨167, true, (101003/500000)⟩, ⟨467, true, (63297/500000)⟩, ⟨146, true, (9669/40000)⟩, ⟨368, true, (40621/250000)⟩, ⟨135, false, (654453/1000000)⟩, ⟨134, false, (167617/250000)⟩, ⟨234, true, (127027/1000000)⟩, ⟨169, true, (172939/1000000)⟩, ⟨139, false, (330799/500000)⟩, ⟨39, true, (27237/62500)⟩, ⟨35, true, (121881/250000)⟩, ⟨168, true, (37093/250000)⟩, ⟨257, true, (68327/500000)⟩, ⟨139, true, (68939/250000)⟩, ⟨47, true, (6793/50000)⟩, ⟨29, true, (21443/125000)⟩, ⟨379, true, (218877/1000000)⟩, ⟨69, true, (178817/1000000)⟩, ⟨247, true, (114809/500000)⟩, ⟨126, true, (6633/62500)⟩, ⟨148, true, (161341/1000000)⟩, ⟨248, true, (100203/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 51, 52, 54, 55, 57, 58, 59, 60, 62, 66, 69, 72, 73, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 64, [44, 10, 64], ⟨249, true, (764577/1000000)⟩⟩, ⟨.polynomial 64, [55, 11, 65], ⟨247, false, (341409/1000000)⟩⟩, ⟨.polynomial 65, [78, 77, 21], ⟨259, true, (41559/100000)⟩⟩, ⟨.polynomial 66, [48, 14, 29], ⟨127, true, (420201/1000000)⟩⟩, ⟨.polynomial 85, [49, 19, 41], ⟨128, true, (98411/250000)⟩⟩, ⟨.polynomial 101, [16, 80, 28], ⟨279, true, (45583/100000)⟩⟩, ⟨.polynomial 101, [12, 17, 81], ⟨679, false, (334021/1000000)⟩⟩, ⟨.polynomial 67, [22, 82, 29], ⟨289, true, (514941/1000000)⟩⟩]
def state71 : List Endpoint := [⟨289, true, (514941/1000000)⟩, ⟨679, false, (334021/1000000)⟩, ⟨279, true, (45583/100000)⟩, ⟨128, true, (98411/250000)⟩, ⟨127, true, (420201/1000000)⟩, ⟨259, true, (41559/100000)⟩, ⟨247, false, (341409/1000000)⟩, ⟨249, true, (764577/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 68, [13, 50, 72], ⟨349, true, (94461/200000)⟩⟩, ⟨.polynomial 2, [75, 73, 25], ⟨149, true, (408127/1000000)⟩⟩, ⟨.polynomial 115, [37, 74, 33], ⟨469, true, (470357/1000000)⟩⟩, ⟨.polynomial 102, [19, 86, 12, 22, 17], ⟨236, true, (109881/1000000)⟩⟩, ⟨.polynomial 70, [56, 87, 11, 23, 18], ⟨246, true, (99277/500000)⟩⟩, ⟨.polynomial 86, [24, 5, 88, 20, 19], ⟨268, true, (145483/1000000)⟩⟩, ⟨.polynomial 9, [17, 5, 49, 87, 75], ⟨389, true, (246979/1000000)⟩⟩, ⟨.polynomial 116, [19, 80, 55, 62, 13], ⟨48, true, (37323/250000)⟩⟩]
def state72 : List Endpoint := [⟨48, true, (37323/250000)⟩, ⟨389, true, (246979/1000000)⟩, ⟨268, true, (145483/1000000)⟩, ⟨246, true, (99277/500000)⟩, ⟨236, true, (109881/1000000)⟩, ⟨469, true, (470357/1000000)⟩, ⟨149, true, (408127/1000000)⟩, ⟨349, true, (94461/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 123, [48, 62, 16, 89, 47], ⟨248, true, (6617/62500)⟩⟩, ⟨.polynomial 13, [0, 84, 16, 85, 73], ⟨489, true, (117321/1000000)⟩⟩, ⟨.polynomial 87, [18, 83, 1, 84, 16], ⟨148, true, (7069/40000)⟩⟩, ⟨.polynomial 16, [93, 83, 10, 85, 70], ⟨347, true, (160583/1000000)⟩⟩, ⟨.polynomial 20, [68, 10, 98, 94, 54], ⟨14, true, (24989/100000)⟩⟩, ⟨.polynomial 21, [69, 84, 99, 93, 55], ⟨15, true, (104437/1000000)⟩⟩, ⟨.polynomial 124, [31, 97, 65, 33, 15], ⟨26, true, (95113/1000000)⟩⟩, ⟨.polynomial 74, [99, 12, 98, 47, 43], ⟨569, true, (242047/1000000)⟩⟩]
def state73 : List Endpoint := [⟨569, true, (242047/1000000)⟩, ⟨26, true, (95113/1000000)⟩, ⟨15, true, (104437/1000000)⟩, ⟨14, true, (24989/100000)⟩, ⟨347, true, (160583/1000000)⟩, ⟨148, true, (7069/40000)⟩, ⟨489, true, (117321/1000000)⟩, ⟨248, true, (6617/62500)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 103, [35, 57, 99, 50, 17], ⟨126, true, (57133/500000)⟩⟩, ⟨.polynomial 120, [39, 58, 95, 14, 38], ⟨369, true, (17583/100000)⟩⟩, ⟨.polynomial 125, [64, 92, 22, 95, 24], ⟨157, true, (151687/1000000)⟩⟩, ⟨.polynomial 88, [23, 92, 34, 93, 25], ⟨178, true, (87577/500000)⟩⟩, ⟨.polynomial 22, [24, 92, 22, 94, 78], ⟨247, true, (238827/1000000)⟩⟩, ⟨.polynomial 22, [25, 93, 23, 95, 27], ⟨179, true, (238631/1000000)⟩⟩, ⟨.polynomial 23, [71, 20, 108, 29, 88], ⟨129, true, (168209/1000000)⟩⟩, ⟨.polynomial 26, [14, 74, 13, 8, 30, 108, 84], ⟨46, true, (7217/62500)⟩⟩]
def state74 : List Endpoint := [⟨46, true, (7217/62500)⟩, ⟨129, true, (168209/1000000)⟩, ⟨179, true, (238631/1000000)⟩, ⟨247, true, (238827/1000000)⟩, ⟨178, true, (87577/500000)⟩, ⟨157, true, (151687/1000000)⟩, ⟨369, true, (17583/100000)⟩, ⟨126, true, (57133/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 90, [22, 111, 71, 0, 23, 81, 63], ⟨69, true, (94073/500000)⟩⟩, ⟨.polynomial 92, [58, 74, 110, 32, 17, 108, 86], ⟨46, true, (7399/62500)⟩⟩, ⟨.polynomial 33, [101, 42, 31, 14, 33, 105, 90], ⟨379, true, (226633/1000000)⟩⟩, ⟨.polynomial 105, [115, 24, 4, 1, 113, 22, 48], ⟨29, true, (22907/125000)⟩⟩, ⟨.polynomial 34, [72, 102, 14, 16, 84, 105, 66], ⟨47, true, (138289/1000000)⟩⟩, ⟨.polynomial 106, [85, 101, 115, 17, 72, 103, 55], ⟨139, true, (294397/1000000)⟩⟩, ⟨.polynomial 35, [33, 102, 30, 104, 7, 103, 36], ⟨189, true, (293319/1000000)⟩⟩, ⟨.polynomial 126, [71, 12, 39, 110, 41, 108, 70], ⟨257, true, (36599/250000)⟩⟩]
def state75 : List Endpoint := [⟨257, true, (36599/250000)⟩, ⟨189, true, (293319/1000000)⟩, ⟨139, true, (294397/1000000)⟩, ⟨47, true, (138289/1000000)⟩, ⟨29, true, (22907/125000)⟩, ⟨379, true, (226633/1000000)⟩, ⟨46, true, (7399/62500)⟩, ⟨69, true, (94073/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨257, true, (36599/250000)⟩, ⟨189, true, (293319/1000000)⟩, ⟨139, true, (294397/1000000)⟩, ⟨47, true, (138289/1000000)⟩, ⟨29, true, (22907/125000)⟩, ⟨379, true, (226633/1000000)⟩, ⟨46, true, (7399/62500)⟩, ⟨69, true, (94073/500000)⟩, ⟨129, true, (168209/1000000)⟩, ⟨179, true, (238631/1000000)⟩, ⟨247, true, (238827/1000000)⟩, ⟨178, true, (87577/500000)⟩, ⟨157, true, (151687/1000000)⟩, ⟨369, true, (17583/100000)⟩, ⟨126, true, (57133/500000)⟩, ⟨569, true, (242047/1000000)⟩, ⟨26, true, (95113/1000000)⟩, ⟨14, true, (24989/100000)⟩, ⟨347, true, (160583/1000000)⟩, ⟨148, true, (7069/40000)⟩, ⟨248, true, (6617/62500)⟩, ⟨48, true, (37323/250000)⟩, ⟨389, true, (246979/1000000)⟩, ⟨268, true, (145483/1000000)⟩, ⟨246, true, (99277/500000)⟩, ⟨236, true, (109881/1000000)⟩, ⟨279, true, (45583/100000)⟩, ⟨279, false, (33693/62500)⟩, ⟨278, true, (55701/250000)⟩, ⟨237, true, (199301/1000000)⟩, ⟨67, true, (25227/200000)⟩, ⟨267, true, (112067/1000000)⟩, ⟨469, false, (116311/200000)⟩, ⟨17, true, (33447/200000)⟩, ⟨137, false, (266971/500000)⟩, ⟨689, true, (282797/1000000)⟩, ⟨167, true, (101003/500000)⟩, ⟨146, true, (9669/40000)⟩, ⟨368, true, (40621/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨39, false, (4167827673/5000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 34, 46, 47, 48, 49, 51, 52, 57, 61, 62, 66, 68, 69, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 121, [39, 35, 2, 64, 65, 38, 50], ⟨168, true, (19319/125000)⟩⟩, ⟨.polynomial 96, [17, 7, 25], ⟨24, true, (412051/1000000)⟩⟩, ⟨.polynomial 127, [18, 32, 33], ⟨27, true, (66663/200000)⟩⟩, ⟨.polynomial 108, [28, 17, 61], ⟨123, true, (317147/1000000)⟩⟩, ⟨.polynomial 43, [29, 66, 17], ⟨239, true, (378711/1000000)⟩⟩, ⟨.polynomial 44, [15, 5, 62], ⟨245, true, (478223/1000000)⟩⟩, ⟨.polynomial 109, [30, 20, 43], ⟨124, true, (110909/200000)⟩⟩, ⟨.polynomial 45, [52, 33, 60], ⟨247, false, (163769/500000)⟩⟩]
def state76 : List Endpoint := [⟨247, false, (163769/500000)⟩, ⟨124, true, (110909/200000)⟩, ⟨245, true, (478223/1000000)⟩, ⟨239, true, (378711/1000000)⟩, ⟨123, true, (317147/1000000)⟩, ⟨27, true, (66663/200000)⟩, ⟨24, true, (412051/1000000)⟩, ⟨168, true, (19319/125000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 45, [18, 34, 61], ⟨249, true, (787657/1000000)⟩⟩, ⟨.polynomial 46, [72, 71, 24], ⟨259, true, (428047/1000000)⟩⟩, ⟨.polynomial 111, [24, 41, 46], ⟨127, true, (428339/1000000)⟩⟩, ⟨.polynomial 47, [25, 34, 10], ⟨128, true, (414301/1000000)⟩⟩, ⟨.polynomial 49, [35, 74, 47], ⟨289, true, (1629/3125)⟩⟩, ⟨.polynomial 50, [31, 72, 70], ⟨345, true, (346583/1000000)⟩⟩, ⟨.polynomial 51, [32, 19, 67], ⟨349, true, (60027/125000)⟩⟩, ⟨.polynomial 112, [49, 20, 56], ⟨139, false, (648437/1000000)⟩⟩]
def state77 : List Endpoint := [⟨139, false, (648437/1000000)⟩, ⟨349, true, (60027/125000)⟩, ⟨345, true, (346583/1000000)⟩, ⟨289, true, (1629/3125)⟩, ⟨128, true, (414301/1000000)⟩, ⟨127, true, (428339/1000000)⟩, ⟨259, true, (428047/1000000)⟩, ⟨249, true, (787657/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 52, [73, 71, 28], ⟨145, true, (337687/1000000)⟩⟩, ⟨.polynomial 53, [72, 70, 26], ⟨149, true, (424631/1000000)⟩⟩, ⟨.polynomial 98, [0, 50], ⟨169, true, (45809/250000)⟩⟩, ⟨.polynomial 113, [48, 11], ⟨234, true, (13549/100000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (662313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 44, 85, 37, 38, 14, 40], ⟨146, true, (25937/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 45, 86, 38, 55, 11, 33], ⟨167, true, (21243/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 81, 63, 89, 44, 83, 42], ⟨468, true, (56401/500000)⟩⟩]
def state78 : List Endpoint := [⟨468, true, (56401/500000)⟩, ⟨167, true, (21243/100000)⟩, ⟨146, true, (25937/100000)⟩, ⟨134, false, (662313/1000000)⟩, ⟨234, true, (13549/100000)⟩, ⟨169, true, (45809/250000)⟩, ⟨149, true, (424631/1000000)⟩, ⟨145, true, (337687/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 82, 38, 49, 18, 10, 7], ⟨456, true, (89777/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 83, 39, 50, 16, 10, 7], ⟨469, true, (7588/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 84, 40, 51, 52, 31, 35], ⟨679, true, (65263/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 85, 41, 52, 14, 49, 28], ⟨689, true, (73379/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [73, 2, 90, 52, 73], ⟨246, false, (37217/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [74, 3, 91, 53, 19, 85], ⟨569, true, (247067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [75, 83, 56, 40, 28, 79], ⟨47, false, (269823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [76, 84, 57, 41, 39, 13], ⟨179, true, (47743/200000)⟩⟩]
def state79 : List Endpoint := [⟨179, true, (47743/200000)⟩, ⟨47, false, (269823/1000000)⟩, ⟨569, true, (247067/1000000)⟩, ⟨246, false, (37217/125000)⟩, ⟨689, true, (73379/250000)⟩, ⟨679, true, (65263/250000)⟩, ⟨469, true, (7588/15625)⟩, ⟨456, true, (89777/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨179, true, (47743/200000)⟩, ⟨47, false, (269823/1000000)⟩, ⟨569, true, (247067/1000000)⟩, ⟨246, false, (37217/125000)⟩, ⟨689, true, (73379/250000)⟩, ⟨679, true, (65263/250000)⟩, ⟨469, true, (7588/15625)⟩, ⟨456, true, (89777/250000)⟩, ⟨468, true, (56401/500000)⟩, ⟨167, true, (21243/100000)⟩, ⟨146, true, (25937/100000)⟩, ⟨134, false, (662313/1000000)⟩, ⟨234, true, (13549/100000)⟩, ⟨169, true, (45809/250000)⟩, ⟨149, true, (424631/1000000)⟩, ⟨139, false, (648437/1000000)⟩, ⟨349, true, (60027/125000)⟩, ⟨289, true, (1629/3125)⟩, ⟨128, true, (414301/1000000)⟩, ⟨259, true, (428047/1000000)⟩, ⟨249, true, (787657/1000000)⟩, ⟨239, true, (378711/1000000)⟩, ⟨123, true, (317147/1000000)⟩, ⟨27, true, (66663/200000)⟩, ⟨47, true, (138289/1000000)⟩, ⟨29, true, (22907/125000)⟩, ⟨379, true, (226633/1000000)⟩, ⟨46, true, (7399/62500)⟩, ⟨69, true, (94073/500000)⟩, ⟨129, true, (168209/1000000)⟩, ⟨247, true, (238827/1000000)⟩, ⟨369, true, (17583/100000)⟩, ⟨126, true, (57133/500000)⟩, ⟨347, true, (160583/1000000)⟩, ⟨148, true, (7069/40000)⟩, ⟨248, true, (6617/62500)⟩, ⟨279, false, (33693/62500)⟩, ⟨278, true, (55701/250000)⟩, ⟨237, true, (199301/1000000)⟩, ⟨267, true, (112067/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨124, false, (54741591881/62500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 27, 28, 29, 35, 36, 37, 38, 39, 40, 42, 45, 46, 50, 51, 52, 59, 60, 61, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [36, 5, 61, 39, 23, 25], ⟨26, true, (95597/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [37, 6, 62, 40, 39, 22], ⟨236, true, (113109/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [38, 7, 63, 41, 32, 22], ⟨246, true, (204941/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [39, 8, 64, 42, 40, 20], ⟨268, true, (146801/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [40, 9, 65, 43, 16, 37, 20], ⟨346, true, (211481/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [41, 10, 66, 44, 52, 59, 19], ⟨146, false, (438373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [50, 62, 64, 39, 4, 3, 68], ⟨267, true, (57423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [51, 63, 65, 40, 28, 27, 26], ⟨279, true, (460459/1000000)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (460459/1000000)⟩, ⟨267, true, (57423/500000)⟩, ⟨146, false, (438373/1000000)⟩, ⟨346, true, (211481/1000000)⟩, ⟨268, true, (146801/1000000)⟩, ⟨246, true, (204941/1000000)⟩, ⟨236, true, (113109/1000000)⟩, ⟨26, true, (95597/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 8, 60, 62, 35, 49, 36], ⟨67, true, (65427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [52, 9, 61, 63, 21, 31, 30], ⟨237, true, (4209/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [53, 10, 62, 64, 45, 28, 27], ⟨278, true, (233577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [54, 11, 63, 65, 57, 40], ⟨279, false, (26873/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [55, 12, 64, 66, 72, 28], ⟨347, true, (161979/1000000)⟩⟩, ⟨.polynomial 114, [12, 40, 10], ⟨24, true, (209461/500000)⟩⟩, ⟨.polynomial 99, [12, 75, 45], ⟨239, true, (381939/1000000)⟩⟩, ⟨.polynomial 100, [12, 47, 25], ⟨124, true, (578577/1000000)⟩⟩]
def state81 : List Endpoint := [⟨124, true, (578577/1000000)⟩, ⟨239, true, (381939/1000000)⟩, ⟨24, true, (209461/500000)⟩, ⟨347, true, (161979/1000000)⟩, ⟨279, false, (26873/50000)⟩, ⟨278, true, (233577/1000000)⟩, ⟨237, true, (4209/20000)⟩, ⟨67, true, (65427/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 64, [46, 8, 68], ⟨249, true, (396143/500000)⟩⟩, ⟨.polynomial 64, [63, 9, 69], ⟨247, false, (322909/1000000)⟩⟩, ⟨.polynomial 65, [80, 79, 20], ⟨259, true, (433067/1000000)⟩⟩, ⟨.polynomial 66, [51, 12, 28], ⟨127, true, (220771/500000)⟩⟩, ⟨.polynomial 101, [13, 81, 25], ⟨279, true, (234449/500000)⟩⟩, ⟨.polynomial 101, [9, 14, 82], ⟨679, false, (164807/500000)⟩⟩, ⟨.polynomial 67, [18, 83, 26], ⟨289, true, (533317/1000000)⟩⟩, ⟨.polynomial 68, [10, 49, 75], ⟨349, true, (120403/250000)⟩⟩]
def state82 : List Endpoint := [⟨349, true, (120403/250000)⟩, ⟨289, true, (533317/1000000)⟩, ⟨679, false, (164807/500000)⟩, ⟨279, true, (234449/500000)⟩, ⟨127, true, (220771/500000)⟩, ⟨259, true, (433067/1000000)⟩, ⟨247, false, (322909/1000000)⟩, ⟨249, true, (396143/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 2, [78, 76, 24], ⟨149, true, (84943/200000)⟩⟩, ⟨.polynomial 102, [15, 86, 10, 18, 13], ⟨236, true, (118029/1000000)⟩⟩, ⟨.polynomial 70, [56, 87, 9, 19, 14], ⟨246, true, (210623/1000000)⟩⟩, ⟨.polynomial 86, [20, 4, 88, 16, 15], ⟨268, true, (154377/1000000)⟩⟩, ⟨.polynomial 116, [14, 81, 52, 63, 10], ⟨48, true, (165993/1000000)⟩⟩, ⟨.polynomial 123, [41, 63, 13, 88, 40], ⟨248, true, (58697/500000)⟩⟩, ⟨.polynomial 87, [14, 83, 0, 84, 12], ⟨148, true, (50111/250000)⟩⟩, ⟨.polynomial 16, [91, 83, 7, 85, 74], ⟨347, true, (6489/40000)⟩⟩]
def state83 : List Endpoint := [⟨347, true, (6489/40000)⟩, ⟨148, true, (50111/250000)⟩, ⟨248, true, (58697/500000)⟩, ⟨48, true, (165993/1000000)⟩, ⟨268, true, (154377/1000000)⟩, ⟨246, true, (210623/1000000)⟩, ⟨236, true, (118029/1000000)⟩, ⟨149, true, (84943/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨347, true, (6489/40000)⟩, ⟨148, true, (50111/250000)⟩, ⟨48, true, (165993/1000000)⟩, ⟨268, true, (154377/1000000)⟩, ⟨246, true, (210623/1000000)⟩, ⟨236, true, (118029/1000000)⟩, ⟨149, true, (84943/200000)⟩, ⟨679, false, (164807/500000)⟩, ⟨279, true, (234449/500000)⟩, ⟨127, true, (220771/500000)⟩, ⟨259, true, (433067/1000000)⟩, ⟨247, false, (322909/1000000)⟩, ⟨249, true, (396143/500000)⟩, ⟨278, true, (233577/1000000)⟩, ⟨237, true, (4209/20000)⟩, ⟨67, true, (65427/500000)⟩, ⟨267, true, (57423/500000)⟩, ⟨146, false, (438373/1000000)⟩, ⟨346, true, (211481/1000000)⟩, ⟨47, false, (269823/1000000)⟩, ⟨246, false, (37217/125000)⟩, ⟨469, true, (7588/15625)⟩, ⟨456, true, (89777/250000)⟩, ⟨468, true, (56401/500000)⟩, ⟨167, true, (21243/100000)⟩, ⟨146, true, (25937/100000)⟩, ⟨169, true, (45809/250000)⟩, ⟨139, false, (648437/1000000)⟩, ⟨29, true, (22907/125000)⟩, ⟨69, true, (94073/500000)⟩, ⟨13, true, (61061/200000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨289, false, (54773/62500)⟩, ⟨249, false, (54773/62500)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨49, false, (13108432539/15625000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 21, 22, 23, 25, 26, 27, 33, 35, 38, 39, 40, 41, 42, 45, 47, 57, 60, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 20, [30, 6, 51, 47, 27], ⟨14, true, (65693/250000)⟩⟩, ⟨.polynomial 124, [16, 49, 30, 17, 8], ⟨26, true, (4099/40000)⟩⟩, ⟨.polynomial 74, [51, 23, 50, 24, 22], ⟨569, true, (13193/50000)⟩⟩, ⟨.polynomial 103, [19, 29, 51, 27, 10], ⟨126, true, (6189/50000)⟩⟩, ⟨.polynomial 120, [22, 30, 49, 25, 21], ⟨369, true, (191423/1000000)⟩⟩, ⟨.polynomial 88, [14, 46, 18, 47, 16], ⟨178, true, (97219/500000)⟩⟩, ⟨.polynomial 22, [15, 46, 14, 48, 37], ⟨247, true, (15513/62500)⟩⟩, ⟨.polynomial 22, [16, 47, 15, 49, 18], ⟨179, true, (65553/250000)⟩⟩]
def state84 : List Endpoint := [⟨179, true, (65553/250000)⟩, ⟨247, true, (15513/62500)⟩, ⟨178, true, (97219/500000)⟩, ⟨369, true, (191423/1000000)⟩, ⟨126, true, (6189/50000)⟩, ⟨569, true, (13193/50000)⟩, ⟨26, true, (4099/40000)⟩, ⟨14, true, (65693/250000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 23, [36, 14, 59, 20, 46], ⟨129, true, (180601/1000000)⟩⟩, ⟨.polynomial 128, [2, 60, 49, 61, 17, 8, 44], ⟨17, true, (44201/250000)⟩⟩, ⟨.polynomial 92, [33, 38, 60, 22, 12, 58, 44], ⟨46, true, (783/6250)⟩⟩, ⟨.polynomial 33, [54, 25, 21, 11, 23, 57, 47], ⟨379, true, (236969/1000000)⟩⟩, ⟨.polynomial 105, [64, 33, 3, 1, 63, 16, 29], ⟨29, true, (99661/500000)⟩⟩, ⟨.polynomial 129, [65, 53, 64, 6, 0, 55, 32], ⟨129, true, (2911/15625)⟩⟩, ⟨.polynomial 108, [19, 10, 59], ⟨123, true, (334809/1000000)⟩⟩, ⟨.polynomial 43, [20, 63, 10], ⟨239, true, (100613/250000)⟩⟩]
def state85 : List Endpoint := [⟨239, true, (100613/250000)⟩, ⟨123, true, (334809/1000000)⟩, ⟨129, true, (2911/15625)⟩, ⟨29, true, (99661/500000)⟩, ⟨379, true, (236969/1000000)⟩, ⟨46, true, (783/6250)⟩, ⟨17, true, (44201/250000)⟩, ⟨129, true, (180601/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 109, [20, 12, 41], ⟨124, true, (593773/1000000)⟩⟩, ⟨.polynomial 97, [21, 52, 65], ⟨469, false, (114549/200000)⟩⟩, ⟨.polynomial 45, [53, 26, 58], ⟨247, false, (31447/100000)⟩⟩, ⟨.polynomial 45, [12, 54, 59], ⟨279, false, (13379/25000)⟩⟩, ⟨.polynomial 45, [13, 28, 60], ⟨249, true, (405053/500000)⟩⟩, ⟨.polynomial 46, [70, 69, 18], ⟨259, true, (22493/50000)⟩⟩, ⟨.polynomial 111, [18, 38, 46], ⟨127, true, (28191/62500)⟩⟩, ⟨.polynomial 51, [23, 11, 63], ⟨349, true, (246097/500000)⟩⟩]
def state86 : List Endpoint := [⟨349, true, (246097/500000)⟩, ⟨127, true, (28191/62500)⟩, ⟨259, true, (22493/50000)⟩, ⟨249, true, (405053/500000)⟩, ⟨279, false, (13379/25000)⟩, ⟨247, false, (31447/100000)⟩, ⟨469, false, (114549/200000)⟩, ⟨124, true, (593773/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨349, true, (246097/500000)⟩, ⟨127, true, (28191/62500)⟩, ⟨259, true, (22493/50000)⟩, ⟨249, true, (405053/500000)⟩, ⟨279, false, (13379/25000)⟩, ⟨247, false, (31447/100000)⟩, ⟨469, false, (114549/200000)⟩, ⟨124, true, (593773/1000000)⟩, ⟨239, true, (100613/250000)⟩, ⟨123, true, (334809/1000000)⟩, ⟨129, true, (2911/15625)⟩, ⟨379, true, (236969/1000000)⟩, ⟨17, true, (44201/250000)⟩, ⟨179, true, (65553/250000)⟩, ⟨247, true, (15513/62500)⟩, ⟨178, true, (97219/500000)⟩, ⟨369, true, (191423/1000000)⟩, ⟨126, true, (6189/50000)⟩, ⟨26, true, (4099/40000)⟩, ⟨14, true, (65693/250000)⟩, ⟨347, true, (6489/40000)⟩, ⟨148, true, (50111/250000)⟩, ⟨268, true, (154377/1000000)⟩, ⟨246, true, (210623/1000000)⟩, ⟨236, true, (118029/1000000)⟩, ⟨279, true, (234449/500000)⟩, ⟨237, true, (4209/20000)⟩, ⟨267, true, (57423/500000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 32, 38, 40, 55, 56, 57, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 53, [36, 35, 13], ⟨149, true, (112053/250000)⟩⟩, ⟨.polynomial 98, [0, 7], ⟨169, true, (24659/125000)⟩⟩, ⟨.polynomial 113, [28, 7], ⟨234, true, (145757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [37, 25, 47, 21, 22, 10, 24], ⟨146, true, (283847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [38, 26, 48, 22, 16, 5, 19], ⟨167, true, (56527/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [38, 44, 22, 29, 8, 5, 4], ⟨469, true, (507673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [39, 45, 23, 30, 31, 17, 19], ⟨679, true, (274301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [38, 1, 49, 30, 9, 44], ⟨569, true, (270469/1000000)⟩⟩]
def state87 : List Endpoint := [⟨569, true, (270469/1000000)⟩, ⟨679, true, (274301/1000000)⟩, ⟨469, true, (507673/1000000)⟩, ⟨167, true, (56527/250000)⟩, ⟨146, true, (283847/1000000)⟩, ⟨234, true, (145757/1000000)⟩, ⟨169, true, (24659/125000)⟩, ⟨149, true, (112053/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [12, 1, 50, 35, 34, 16], ⟨236, true, (61469/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [13, 2, 51, 36, 23, 12], ⟨246, true, (216983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [40, 48, 50, 30, 1, 0, 53], ⟨267, true, (1851/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [41, 49, 51, 31, 19, 14, 13], ⟨279, true, (241787/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [41, 25, 47, 48, 9, 21, 20], ⟨237, true, (224399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [42, 26, 48, 49, 44, 23], ⟨279, false, (133567/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [43, 27, 49, 50, 55, 14], ⟨347, true, (41023/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [44, 28, 50, 51, 11, 9], ⟨467, true, (69823/500000)⟩⟩]
def state88 : List Endpoint := [⟨467, true, (69823/500000)⟩, ⟨347, true, (41023/250000)⟩, ⟨279, false, (133567/250000)⟩, ⟨237, true, (224399/1000000)⟩, ⟨279, true, (241787/500000)⟩, ⟨267, true, (1851/15625)⟩, ⟨246, true, (216983/1000000)⟩, ⟨236, true, (61469/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨467, true, (69823/500000)⟩, ⟨347, true, (41023/250000)⟩, ⟨279, false, (133567/250000)⟩, ⟨237, true, (224399/1000000)⟩, ⟨279, true, (241787/500000)⟩, ⟨267, true, (1851/15625)⟩, ⟨236, true, (61469/500000)⟩, ⟨569, true, (270469/1000000)⟩, ⟨679, true, (274301/1000000)⟩, ⟨469, true, (507673/1000000)⟩, ⟨167, true, (56527/250000)⟩, ⟨169, true, (24659/125000)⟩, ⟨379, true, (236969/1000000)⟩, ⟨247, true, (15513/62500)⟩, ⟨369, true, (191423/1000000)⟩, ⟨126, true, (6189/50000)⟩, ⟨179, false, (42641/125000)⟩, ⟨149, false, (26356375261/50000000000)⟩, ⟨249, false, (54773/62500)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 27, 30, 32, 33, 44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 99, [6, 27, 14], ⟨239, true, (407361/1000000)⟩⟩, ⟨.polynomial 64, [14, 5, 22], ⟨249, true, (412391/500000)⟩⟩, ⟨.polynomial 64, [20, 6, 23], ⟨247, false, (149897/500000)⟩⟩, ⟨.polynomial 65, [31, 30, 10], ⟨259, true, (456469/1000000)⟩⟩, ⟨.polynomial 66, [19, 9, 14], ⟨127, true, (7318/15625)⟩⟩, ⟨.polynomial 101, [10, 32, 13], ⟨279, true, (97153/200000)⟩⟩, ⟨.polynomial 101, [8, 11, 33], ⟨679, false, (80701/250000)⟩⟩, ⟨.polynomial 68, [8, 19, 28], ⟨349, true, (494061/1000000)⟩⟩]
def state89 : List Endpoint := [⟨349, true, (494061/1000000)⟩, ⟨679, false, (80701/250000)⟩, ⟨279, true, (97153/200000)⟩, ⟨127, true, (7318/15625)⟩, ⟨259, true, (456469/1000000)⟩, ⟨247, false, (149897/500000)⟩, ⟨249, true, (412391/500000)⟩, ⟨239, true, (407361/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 102, [11, 35, 7, 13, 10], ⟨236, true, (25877/200000)⟩⟩, ⟨.polynomial 16, [35, 30, 1, 31, 26], ⟨347, true, (82211/500000)⟩⟩, ⟨.polynomial 130, [15, 19, 37, 10, 3], ⟨246, true, (11327/50000)⟩⟩, ⟨.polynomial 103, [16, 22, 38, 21, 4], ⟨126, true, (137537/1000000)⟩⟩, ⟨.polynomial 22, [7, 33, 6, 34, 28], ⟨247, true, (65029/250000)⟩⟩, ⟨.polynomial 22, [8, 34, 7, 35, 10], ⟨179, true, (295979/1000000)⟩⟩, ⟨.polynomial 33, [37, 17, 10, 4, 12, 39, 33], ⟨379, true, (31273/125000)⟩⟩, ⟨.polynomial 45, [2, 33, 36], ⟨279, false, (130813/250000)⟩⟩]
def state90 : List Endpoint := [⟨279, false, (130813/250000)⟩, ⟨379, true, (31273/125000)⟩, ⟨179, true, (295979/1000000)⟩, ⟨247, true, (65029/250000)⟩, ⟨126, true, (137537/1000000)⟩, ⟨246, true, (11327/50000)⟩, ⟨347, true, (82211/500000)⟩, ⟨236, true, (25877/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 45, [3, 10, 37], ⟨249, true, (838881/1000000)⟩⟩, ⟨.polynomial 48, [22, 44, 1], ⟨679, false, (77947/250000)⟩⟩, ⟨.polynomial 51, [8, 3, 39], ⟨349, true, (253803/500000)⟩⟩, ⟨.polynomial 53, [41, 40, 5], ⟨149, true, (481979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 44, 8, 11, 3, 1, 0], ⟨469, true, (107563/200000)⟩⟩]
def state91 : List Endpoint := [⟨469, true, (107563/200000)⟩, ⟨149, true, (481979/1000000)⟩, ⟨349, true, (253803/500000)⟩, ⟨679, false, (77947/250000)⟩, ⟨249, true, (838881/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨249, false, (54773/62500)⟩, ⟨469, true, (107563/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (11327/50000)⟩, ⟨267, true, (1851/15625)⟩, ⟨467, true, (69823/500000)⟩, ⟨679, false, (77947/250000)⟩]
def zeroTest : BaryTest := ⟨(2,4,9),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-34578849/219092000000) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS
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
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate91 (⟨249, false, (54773/62500)⟩) (by decide +kernel), hstate91 (⟨469, true, (107563/200000)⟩) (by decide +kernel), hstate91 (⟨269, true, (93/1000)⟩) (by decide +kernel), hstate91 (⟨246, true, (11327/50000)⟩) (by decide +kernel), hstate91 (⟨267, true, (1851/15625)⟩) (by decide +kernel), hstate91 (⟨467, true, (69823/500000)⟩) (by decide +kernel), hstate91 (⟨679, false, (77947/250000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpmm
