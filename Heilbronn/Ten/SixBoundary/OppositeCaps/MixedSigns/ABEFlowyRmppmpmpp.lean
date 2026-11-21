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

/-! The scalar contradiction of the AB/EF route Rmppmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpmpp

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb21 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb14
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (750571/1000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨135, false, (874203/1000000)⟩, ⟨134, false, (437547312073/500000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨34, true, (35399718713/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (93847164737/200000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,5,1) true (874203/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874203/1000000))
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
    cap_seed hs (2,5,1) true (8347503903/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((8347503903/10000000000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1179631263/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1179631263/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(-1,[357, 589]), (1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 5 8 9
def clause : Clause := [[(-1,[358, 69]), (-1,[589, 36]), (1,[389, 56]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 7 8 9
def clause : Clause := [[(-1,[478, 359]), (1,[789, 345]), (-1,[489, 357]), (-1,[479, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 9
def clause : Clause := [[(1,[35, 689]), (-1,[359, 68]), (-1,[59, 368]), (-1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(1,[247, 489]), (-1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(-1,[478, 259]), (1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 5 8 9
def clause : Clause := [[(-1,[58, 139]), (-1,[589, 13]), (1,[89, 135]), (-1,[59, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,5,7,9⟩
def clause : Clause := [[(-1,[45, 479]), (1,[47, 459]), (-1,[49, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(1,[247, 789]), (-1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 74, 53], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 1, [9, 42, 36], ⟨347, false, (376143/1000000)⟩⟩, ⟨.polynomial 2, [7, 43, 27], ⟨378, false, (172337/500000)⟩⟩, ⟨.polynomial 3, [76, 42, 73, 47, 20], ⟨346, true, (50991/500000)⟩⟩, ⟨.polynomial 4, [62, 47, 60, 48, 7], ⟨234, true, (6039/62500)⟩⟩, ⟨.polynomial 5, [63, 45, 61, 47, 8], ⟨235, true, (171801/1000000)⟩⟩, ⟨.polynomial 6, [51, 38, 50, 41, 7], ⟨347, true, (118607/1000000)⟩⟩, ⟨.polynomial 7, [51, 38, 50, 39, 5], ⟨148, true, (6563/50000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (6563/50000)⟩, ⟨347, true, (118607/1000000)⟩, ⟨235, true, (171801/1000000)⟩, ⟨234, true, (6039/62500)⟩, ⟨346, true, (50991/500000)⟩, ⟨378, false, (172337/500000)⟩, ⟨347, false, (376143/1000000)⟩, ⟨56, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 33, 73, 49, 13], ⟨57, true, (66021/500000)⟩⟩, ⟨.polynomial 9, [54, 36, 51, 42, 10], ⟨359, true, (65847/250000)⟩⟩, ⟨.polynomial 10, [52, 35, 51, 38, 15], ⟨157, true, (125593/1000000)⟩⟩, ⟨.polynomial 11, [52, 35, 1, 36, 16], ⟨579, true, (23763/250000)⟩⟩, ⟨.polynomial 12, [83, 39, 74, 54, 14], ⟨15, true, (6037/62500)⟩⟩, ⟨.polynomial 12, [84, 40, 75, 55, 27], ⟨139, true, (20271/200000)⟩⟩, ⟨.polynomial 13, [83, 45, 73, 57, 11], ⟨48, true, (100373/1000000)⟩⟩, ⟨.polynomial 14, [57, 76, 43, 85, 55, 78, 18], ⟨56, true, (134197/1000000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (134197/1000000)⟩, ⟨48, true, (100373/1000000)⟩, ⟨139, true, (20271/200000)⟩, ⟨15, true, (6037/62500)⟩, ⟨579, true, (23763/250000)⟩, ⟨157, true, (125593/1000000)⟩, ⟨359, true, (65847/250000)⟩, ⟨57, true, (66021/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 76, 40, 86, 6, 77, 15], ⟨389, true, (30313/200000)⟩⟩, ⟨.polynomial 16, [87, 68, 78, 11, 86, 70, 38], ⟨368, true, (24591/250000)⟩⟩, ⟨.polynomial 17, [63, 67, 55, 75, 62, 71, 24], ⟨246, true, (21189/200000)⟩⟩, ⟨.polynomial 18, [85, 59, 50, 91, 4, 60, 27], ⟨78, true, (17657/125000)⟩⟩, ⟨.polynomial 19, [52, 60, 51, 62, 12, 61, 28], ⟨178, true, (70139/500000)⟩⟩, ⟨.polynomial 20, [52, 11, 50, 62, 51, 61, 29], ⟨789, true, (105117/1000000)⟩⟩, ⟨.polynomial 21, [75, 8, 68, 64, 72, 61, 34], ⟨569, true, (11569/100000)⟩⟩, ⟨.polynomial 22, [75, 15, 48, 78, 74, 55, 24], ⟨278, true, (145943/1000000)⟩⟩]
def state2 : List Endpoint := [⟨278, true, (145943/1000000)⟩, ⟨569, true, (11569/100000)⟩, ⟨789, true, (105117/1000000)⟩, ⟨178, true, (70139/500000)⟩, ⟨78, true, (17657/125000)⟩, ⟨246, true, (21189/200000)⟩, ⟨368, true, (24591/250000)⟩, ⟨389, true, (30313/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [65, 16, 49, 68, 64, 56, 25], ⟨378, true, (35081/250000)⟩⟩, ⟨.polynomial 24, [67, 92, 12, 21, 96, 61, 43], ⟨146, true, (146869/1000000)⟩⟩, ⟨.polynomial 25, [98, 56, 90, 19, 94, 61, 30], ⟨47, true, (108053/1000000)⟩⟩, ⟨.polynomial 26, [97, 55, 9, 14, 88, 69, 43], ⟨156, true, (33431/250000)⟩⟩, ⟨.polynomial 27, [23, 17, 83, 69, 86, 63, 35], ⟨257, true, (93663/1000000)⟩⟩, ⟨.polynomial 28, [19, 90, 93, 11, 97, 55, 47], ⟨689, true, (63763/500000)⟩⟩, ⟨.polynomial 29, [75, 53, 72, 60, 74, 18, 31], ⟨379, true, (38523/200000)⟩⟩, ⟨.polynomial 30, [3, 61, 5, 19, 67, 54, 32], ⟨679, true, (93119/1000000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (93119/1000000)⟩, ⟨379, true, (38523/200000)⟩, ⟨689, true, (63763/500000)⟩, ⟨257, true, (93663/1000000)⟩, ⟨156, true, (33431/250000)⟩, ⟨47, true, (108053/1000000)⟩, ⟨146, true, (146869/1000000)⟩, ⟨378, true, (35081/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [104, 54, 19, 15, 103, 56, 38], ⟨89, true, (78131/500000)⟩⟩, ⟨.polynomial 32, [103, 94, 15], ⟨38, true, (71091/250000)⟩⟩, ⟨.polynomial 33, [7, 25, 69], ⟨45, true, (66619/200000)⟩⟩, ⟨.polynomial 34, [26, 15, 60], ⟨58, true, (183149/500000)⟩⟩, ⟨.polynomial 35, [89, 82, 13], ⟨259, true, (30169/100000)⟩⟩, ⟨.polynomial 36, [8, 13, 62], ⟨258, true, (166303/500000)⟩⟩, ⟨.polynomial 37, [86, 84, 6], ⟨279, true, (279119/1000000)⟩⟩, ⟨.polynomial 38, [86, 85, 9], ⟨289, true, (156763/500000)⟩⟩]
def state4 : List Endpoint := [⟨289, true, (156763/500000)⟩, ⟨279, true, (279119/1000000)⟩, ⟨258, true, (166303/500000)⟩, ⟨259, true, (30169/100000)⟩, ⟨58, true, (183149/500000)⟩, ⟨45, true, (66619/200000)⟩, ⟨38, true, (71091/250000)⟩, ⟨89, true, (78131/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨289, true, (156763/500000)⟩, ⟨279, true, (279119/1000000)⟩, ⟨258, true, (166303/500000)⟩, ⟨259, true, (30169/100000)⟩, ⟨58, true, (183149/500000)⟩, ⟨45, true, (66619/200000)⟩, ⟨38, true, (71091/250000)⟩, ⟨89, true, (78131/500000)⟩, ⟨379, true, (38523/200000)⟩, ⟨47, true, (108053/1000000)⟩, ⟨378, true, (35081/250000)⟩, ⟨789, true, (105117/1000000)⟩, ⟨178, true, (70139/500000)⟩, ⟨246, true, (21189/200000)⟩, ⟨56, true, (134197/1000000)⟩, ⟨48, true, (100373/1000000)⟩, ⟨139, true, (20271/200000)⟩, ⟨15, true, (6037/62500)⟩, ⟨579, true, (23763/250000)⟩, ⟨157, true, (125593/1000000)⟩, ⟨359, true, (65847/250000)⟩, ⟨57, true, (66021/500000)⟩, ⟨148, true, (6563/50000)⟩, ⟨347, true, (118607/1000000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨125, false, (8347503903/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨123, false, (6575752531/10000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 15, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 40, 41, 42, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 70, 71, 72, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 89, 93, 94, 95, 96, 97, 98, 101, 102, 107, 108, 110, 111, 112, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [23, 57, 53], ⟨345, true, (304607/1000000)⟩⟩, ⟨.polynomial 40, [58, 11, 48], ⟨358, true, (81581/250000)⟩⟩, ⟨.polynomial 41, [55, 53, 21], ⟨145, true, (311593/1000000)⟩⟩, ⟨.polynomial 42, [22, 50, 15], ⟨158, true, (358871/1000000)⟩⟩, ⟨.polynomial 43, [51, 22, 15], ⟨589, true, (293169/1000000)⟩⟩, ⟨.polynomial 44, [8, 49], ⟨59, true, (24551/250000)⟩⟩, ⟨.polynomial 45, [11, 32], ⟨49, true, (45077/250000)⟩⟩, ⟨.polynomial 46, [61, 33], ⟨469, true, (75513/500000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (75513/500000)⟩, ⟨49, true, (45077/250000)⟩, ⟨59, true, (24551/250000)⟩, ⟨589, true, (293169/1000000)⟩, ⟨158, true, (358871/1000000)⟩, ⟨145, true, (311593/1000000)⟩, ⟨358, true, (81581/250000)⟩, ⟨345, true, (304607/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [5], ⟨134, false, (688407/1000000)⟩⟩, ⟨.polynomial 48, [8], ⟨135, false, (695393/1000000)⟩⟩, ⟨.polynomial 49, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [55, 75, 25, 88, 17, 78, 9], ⟨368, true, (939/6250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [55, 74, 82, 89, 6, 15, 7], ⟨569, true, (165097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [52, 1, 83, 87, 30, 71, 9], ⟨156, true, (97563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [53, 2, 84, 88, 85, 30, 59], ⟨169, true, (23591/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [53, 68, 36, 24, 21, 74, 13], ⟨378, true, (15533/100000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (15533/100000)⟩, ⟨169, true, (23591/250000)⟩, ⟨156, true, (97563/500000)⟩, ⟨569, true, (165097/1000000)⟩, ⟨368, true, (939/6250)⟩, ⟨159, false, (249/1000)⟩, ⟨135, false, (695393/1000000)⟩, ⟨134, false, (688407/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 72, 79, 84, 17, 24, 62], ⟨679, true, (13341/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 72, 78, 85, 95, 92, 88], ⟨16, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [50, 4, 81, 82, 42, 17, 78], ⟨346, true, (19727/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [50, 72, 76, 42, 92, 12, 13], ⟨79, true, (141697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 73, 77, 43, 88, 33, 84], ⟨267, true, (95141/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [51, 68, 5, 78, 97, 25], ⟨57, true, (147341/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [52, 69, 6, 79, 46, 55, 87], ⟨247, false, (16597/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [53, 70, 7, 80, 54, 82], ⟨347, false, (69763/200000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (69763/200000)⟩, ⟨247, false, (16597/40000)⟩, ⟨57, true, (147341/1000000)⟩, ⟨267, true, (95141/1000000)⟩, ⟨79, true, (141697/1000000)⟩, ⟨346, true, (19727/125000)⟩, ⟨16, true, (58023/500000)⟩, ⟨679, true, (13341/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [54, 71, 8, 81, 82, 20], ⟨157, true, (13959/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,9, false⟩, [55, 72, 9, 82, 45, 20], ⟨579, true, (1524/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [53, 1, 77, 79, 25, 86], ⟨347, true, (30711/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [53, 1, 76, 80, 42, 31, 34], ⟨78, true, (82077/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [54, 2, 77, 81, 93, 30, 28], ⟨278, true, (36839/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [55, 3, 78, 82, 51, 25, 74], ⟨178, true, (76823/500000)⟩⟩, ⟨.polynomial 50, [104, 12, 86], ⟨13, true, (151023/500000)⟩⟩, ⟨.polynomial 51, [105, 101, 19], ⟨38, true, (4203/12500)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (4203/12500)⟩, ⟨13, true, (151023/500000)⟩, ⟨178, true, (76823/500000)⟩, ⟨278, true, (36839/200000)⟩, ⟨78, true, (82077/500000)⟩, ⟨347, true, (30711/250000)⟩, ⟨579, true, (1524/15625)⟩, ⟨157, true, (13959/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨38, true, (4203/12500)⟩, ⟨13, true, (151023/500000)⟩, ⟨178, true, (76823/500000)⟩, ⟨278, true, (36839/200000)⟩, ⟨78, true, (82077/500000)⟩, ⟨347, true, (30711/250000)⟩, ⟨579, true, (1524/15625)⟩, ⟨157, true, (13959/100000)⟩, ⟨347, false, (69763/200000)⟩, ⟨247, false, (16597/40000)⟩, ⟨57, true, (147341/1000000)⟩, ⟨267, true, (95141/1000000)⟩, ⟨79, true, (141697/1000000)⟩, ⟨346, true, (19727/125000)⟩, ⟨16, true, (58023/500000)⟩, ⟨679, true, (13341/100000)⟩, ⟨378, true, (15533/100000)⟩, ⟨169, true, (23591/250000)⟩, ⟨569, true, (165097/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨135, false, (695393/1000000)⟩, ⟨134, false, (688407/1000000)⟩, ⟨469, true, (75513/500000)⟩, ⟨47, true, (108053/1000000)⟩, ⟨789, true, (105117/1000000)⟩, ⟨246, true, (21189/200000)⟩, ⟨15, true, (6037/62500)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 41, 43, 45, 49, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 52, [23, 10, 52], ⟨45, true, (174197/500000)⟩⟩, ⟨.polynomial 53, [11, 5, 47], ⟨58, true, (80899/200000)⟩⟩, ⟨.polynomial 54, [27, 61, 24], ⟨249, true, (349971/1000000)⟩⟩, ⟨.polynomial 55, [64, 62, 21], ⟨259, true, (351097/1000000)⟩⟩, ⟨.polynomial 56, [15, 63, 19], ⟨279, true, (321551/1000000)⟩⟩, ⟨.polynomial 1, [10, 60, 57], ⟨345, true, (77211/250000)⟩⟩, ⟨.polynomial 2, [61, 22, 52], ⟨358, true, (34133/100000)⟩⟩, ⟨.polynomial 57, [59, 57, 14], ⟨145, true, (32559/100000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (32559/100000)⟩, ⟨358, true, (34133/100000)⟩, ⟨345, true, (77211/250000)⟩, ⟨279, true, (321551/1000000)⟩, ⟨259, true, (351097/1000000)⟩, ⟨249, true, (349971/1000000)⟩, ⟨58, true, (80899/200000)⟩, ⟨45, true, (174197/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 58, [60, 56, 14], ⟨459, true, (17721/62500)⟩⟩, ⟨.polynomial 59, [16, 55, 11], ⟨158, true, (96559/250000)⟩⟩, ⟨.polynomial 60, [56, 16, 34], ⟨589, true, (295653/1000000)⟩⟩, ⟨.polynomial 61, [12, 4, 11, 67, 53], ⟨138, true, (143133/500000)⟩⟩, ⟨.polynomial 62, [74, 60, 9, 61, 21], ⟨489, true, (49643/500000)⟩⟩, ⟨.polynomial 6, [7, 63, 71, 65, 43], ⟨347, true, (24709/200000)⟩⟩, ⟨.polynomial 7, [72, 63, 71, 64, 22], ⟨148, true, (17693/125000)⟩⟩, ⟨.polynomial 8, [87, 61, 13, 70, 48], ⟨57, true, (30807/200000)⟩⟩]
def state10 : List Endpoint := [⟨57, true, (30807/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨347, true, (24709/200000)⟩, ⟨489, true, (49643/500000)⟩, ⟨138, true, (143133/500000)⟩, ⟨589, true, (295653/1000000)⟩, ⟨158, true, (96559/250000)⟩, ⟨459, true, (17721/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [15, 63, 42, 7, 46], ⟨59, true, (106363/1000000)⟩⟩, ⟨.polynomial 9, [11, 64, 73, 8, 47], ⟨359, true, (271857/1000000)⟩⟩, ⟨.polynomial 10, [74, 64, 73, 8, 51], ⟨157, true, (72193/500000)⟩⟩, ⟨.polynomial 11, [74, 8, 1, 65, 52], ⟨579, true, (19891/200000)⟩⟩, ⟨.polynomial 12, [21, 67, 88, 76, 51], ⟨15, true, (99699/1000000)⟩⟩, ⟨.polynomial 12, [22, 68, 89, 77, 59], ⟨139, true, (20923/200000)⟩⟩, ⟨.polynomial 64, [80, 69, 0, 14, 42], ⟨149, true, (107543/1000000)⟩⟩, ⟨.polynomial 65, [11, 70, 1, 13, 43], ⟨189, true, (96389/1000000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (96389/1000000)⟩, ⟨149, true, (107543/1000000)⟩, ⟨139, true, (20923/200000)⟩, ⟨15, true, (99699/1000000)⟩, ⟨579, true, (19891/200000)⟩, ⟨157, true, (72193/500000)⟩, ⟨359, true, (271857/1000000)⟩, ⟨59, true, (106363/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [24, 73, 28, 81, 52], ⟨48, true, (16877/125000)⟩⟩, ⟨.polynomial 66, [19, 39, 17, 96, 81, 94, 46], ⟨56, true, (38793/250000)⟩⟩, ⟨.polynomial 67, [20, 93, 77, 97, 83, 0, 59], ⟨46, true, (6101/62500)⟩⟩, ⟨.polynomial 14, [83, 94, 17, 98, 20, 41, 59], ⟨56, true, (42113/250000)⟩⟩, ⟨.polynomial 68, [18, 98, 16, 11, 21, 96, 48], ⟨89, true, (61099/250000)⟩⟩, ⟨.polynomial 17, [23, 89, 21, 94, 87, 90, 49], ⟨246, true, (143409/1000000)⟩⟩, ⟨.polynomial 69, [20, 95, 18, 91, 23, 90, 50], ⟨268, true, (135587/1000000)⟩⟩, ⟨.polynomial 20, [80, 13, 18, 86, 79, 24, 65], ⟨789, true, (11787/100000)⟩⟩]
def state12 : List Endpoint := [⟨789, true, (11787/100000)⟩, ⟨268, true, (135587/1000000)⟩, ⟨246, true, (143409/1000000)⟩, ⟨89, true, (61099/250000)⟩, ⟨56, true, (42113/250000)⟩, ⟨46, true, (6101/62500)⟩, ⟨56, true, (38793/250000)⟩, ⟨48, true, (16877/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [104, 82, 11, 18, 33, 84, 52], ⟨47, true, (3039/25000)⟩⟩, ⟨.polynomial 71, [105, 82, 26, 0, 33, 85, 70], ⟨347, true, (26827/200000)⟩⟩, ⟨.polynomial 27, [61, 15, 97, 89, 100, 86, 55], ⟨257, true, (121701/1000000)⟩⟩, ⟨.polynomial 72, [29, 52, 27, 88, 93, 53, 55], ⟨469, true, (37883/200000)⟩⟩, ⟨.polynomial 73, [26, 89, 24, 54, 29, 53, 56], ⟨689, true, (10371/62500)⟩⟩, ⟨.polynomial 74, [109, 39, 16, 53, 38, 83, 57], ⟨78, true, (33499/200000)⟩⟩, ⟨.polynomial 75, [109, 11, 51], ⟨34, true, (21777/62500)⟩⟩, ⟨.polynomial 34, [23, 1, 85], ⟨58, true, (41453/100000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (41453/100000)⟩, ⟨34, true, (21777/62500)⟩, ⟨78, true, (33499/200000)⟩, ⟨689, true, (10371/62500)⟩, ⟨469, true, (37883/200000)⟩, ⟨257, true, (121701/1000000)⟩, ⟨347, true, (26827/200000)⟩, ⟨47, true, (3039/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨58, true, (41453/100000)⟩, ⟨34, true, (21777/62500)⟩, ⟨689, true, (10371/62500)⟩, ⟨469, true, (37883/200000)⟩, ⟨257, true, (121701/1000000)⟩, ⟨347, true, (26827/200000)⟩, ⟨47, true, (3039/25000)⟩, ⟨789, true, (11787/100000)⟩, ⟨268, true, (135587/1000000)⟩, ⟨246, true, (143409/1000000)⟩, ⟨89, true, (61099/250000)⟩, ⟨56, true, (42113/250000)⟩, ⟨46, true, (6101/62500)⟩, ⟨48, true, (16877/125000)⟩, ⟨189, true, (96389/1000000)⟩, ⟨149, true, (107543/1000000)⟩, ⟨139, true, (20923/200000)⟩, ⟨579, true, (19891/200000)⟩, ⟨157, true, (72193/500000)⟩, ⟨359, true, (271857/1000000)⟩, ⟨57, true, (30807/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨358, true, (34133/100000)⟩, ⟨279, true, (321551/1000000)⟩, ⟨259, true, (351097/1000000)⟩, ⟨38, true, (4203/12500)⟩, ⟨13, true, (151023/500000)⟩, ⟨178, true, (76823/500000)⟩, ⟨278, true, (36839/200000)⟩, ⟨247, false, (16597/40000)⟩, ⟨79, true, (141697/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨135, false, (695393/1000000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨34, false, (830512066539/1000000000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 24, 25, 33, 35, 36, 40, 41, 42, 43, 49, 52, 59, 60, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [9, 64, 3], ⟨249, true, (13307/31250)⟩⟩, ⟨.polynomial 36, [5, 29, 52], ⟨258, true, (24931/62500)⟩⟩, ⟨.polynomial 38, [10, 66, 4], ⟨289, true, (394523/1000000)⟩⟩, ⟨.polynomial 39, [8, 63, 60], ⟨345, true, (64027/200000)⟩⟩, ⟨.polynomial 77, [36, 23, 35], ⟨139, false, (84067/125000)⟩⟩, ⟨.polynomial 41, [62, 60, 23], ⟨145, true, (165193/500000)⟩⟩, ⟨.polynomial 42, [24, 57, 33], ⟨158, true, (48879/125000)⟩⟩, ⟨.polynomial 43, [58, 24, 14], ⟨589, true, (12413/40000)⟩⟩]
def state14 : List Endpoint := [⟨589, true, (12413/40000)⟩, ⟨158, true, (48879/125000)⟩, ⟨145, true, (165193/500000)⟩, ⟨139, false, (84067/125000)⟩, ⟨345, true, (64027/200000)⟩, ⟨289, true, (394523/1000000)⟩, ⟨258, true, (24931/62500)⟩, ⟨249, true, (13307/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [32, 58], ⟨59, true, (57143/500000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (334807/500000)⟩⟩, ⟨.polynomial 48, [6], ⟨135, false, (135973/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [61, 77, 22, 88, 12, 44, 7], ⟨346, true, (10043/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [62, 78, 23, 89, 37, 81, 34], ⟨368, true, (31851/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [62, 21, 85, 90, 4, 37, 5], ⟨569, true, (93477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 22, 86, 91, 44, 37, 21], ⟨679, true, (19737/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [63, 3, 27, 90, 88, 31, 30], ⟨169, true, (95993/1000000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (95993/1000000)⟩, ⟨679, true, (19737/125000)⟩, ⟨569, true, (93477/500000)⟩, ⟨368, true, (31851/200000)⟩, ⟨346, true, (10043/62500)⟩, ⟨135, false, (135973/200000)⟩, ⟨134, false, (334807/500000)⟩, ⟨59, true, (57143/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 73, 36, 22, 41, 78, 38], ⟨378, true, (169533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 75, 81, 87, 95, 43, 90], ⟨16, true, (118901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 75, 78, 23, 88, 27, 84], ⟨267, true, (101339/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [57, 70, 2, 79, 95, 19], ⟨57, true, (77897/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [58, 71, 3, 80, 94, 11, 30], ⟨79, true, (165953/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [59, 72, 4, 81, 82, 14], ⟨157, true, (145227/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,9, false⟩, [60, 73, 5, 82, 41, 14], ⟨579, true, (51013/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [58, 0, 76, 80, 36, 23, 33], ⟨78, true, (53023/250000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (53023/250000)⟩, ⟨579, true, (51013/500000)⟩, ⟨157, true, (145227/1000000)⟩, ⟨79, true, (165953/1000000)⟩, ⟨57, true, (77897/500000)⟩, ⟨267, true, (101339/1000000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨378, true, (169533/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [59, 1, 77, 81, 91, 22, 21], ⟨278, true, (213387/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [60, 2, 78, 82, 46, 18, 39], ⟨178, true, (164603/1000000)⟩⟩, ⟨.polynomial 50, [101, 8, 85], ⟨13, true, (304901/1000000)⟩⟩, ⟨.polynomial 51, [102, 99, 14], ⟨38, true, (69051/200000)⟩⟩, ⟨.polynomial 52, [34, 8, 85], ⟨45, true, (185177/500000)⟩⟩, ⟨.polynomial 53, [9, 5, 80], ⟨58, true, (230443/500000)⟩⟩, ⟨.polynomial 78, [34, 5, 81], ⟨258, true, (53511/125000)⟩⟩, ⟨.polynomial 55, [97, 95, 17], ⟨259, true, (186477/500000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (186477/500000)⟩, ⟨258, true, (53511/125000)⟩, ⟨58, true, (230443/500000)⟩, ⟨45, true, (185177/500000)⟩, ⟨38, true, (69051/200000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨178, true, (164603/1000000)⟩, ⟨278, true, (213387/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨259, true, (186477/500000)⟩, ⟨258, true, (53511/125000)⟩, ⟨58, true, (230443/500000)⟩, ⟨45, true, (185177/500000)⟩, ⟨38, true, (69051/200000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨178, true, (164603/1000000)⟩, ⟨278, true, (213387/1000000)⟩, ⟨78, true, (53023/250000)⟩, ⟨579, true, (51013/500000)⟩, ⟨157, true, (145227/1000000)⟩, ⟨79, true, (165953/1000000)⟩, ⟨267, true, (101339/1000000)⟩, ⟨16, true, (118901/1000000)⟩, ⟨378, true, (169533/1000000)⟩, ⟨169, true, (95993/1000000)⟩, ⟨679, true, (19737/125000)⟩, ⟨569, true, (93477/500000)⟩, ⟨135, false, (135973/200000)⟩, ⟨134, false, (334807/500000)⟩, ⟨59, true, (57143/500000)⟩, ⟨139, false, (84067/125000)⟩, ⟨345, true, (64027/200000)⟩, ⟨249, true, (13307/31250)⟩, ⟨257, true, (121701/1000000)⟩, ⟨347, true, (26827/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨247, false, (16597/40000)⟩, ⟨159, false, (249/1000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨145, false, (28105524599/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 27, 28, 31, 36, 37, 53, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [12, 59, 16], ⟨279, true, (70447/200000)⟩⟩, ⟨.polynomial 2, [56, 15, 47], ⟨358, true, (355533/1000000)⟩⟩, ⟨.polynomial 57, [54, 52, 12], ⟨145, true, (331227/1000000)⟩⟩, ⟨.polynomial 58, [55, 51, 12], ⟨459, true, (144013/500000)⟩⟩, ⟨.polynomial 59, [14, 50, 10], ⟨158, true, (40283/100000)⟩⟩, ⟨.polynomial 61, [10, 3, 9, 61, 48], ⟨138, true, (18553/62500)⟩⟩, ⟨.polynomial 62, [68, 54, 29, 55, 33], ⟨489, true, (116287/1000000)⟩⟩, ⟨.polynomial 8, [78, 53, 9, 62, 41], ⟨57, true, (81959/500000)⟩⟩]
def state18 : List Endpoint := [⟨57, true, (81959/500000)⟩, ⟨489, true, (116287/1000000)⟩, ⟨138, true, (18553/62500)⟩, ⟨158, true, (40283/100000)⟩, ⟨459, true, (144013/500000)⟩, ⟨145, true, (331227/1000000)⟩, ⟨358, true, (355533/1000000)⟩, ⟨279, true, (70447/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [30, 55, 64, 4, 40], ⟨359, true, (277221/1000000)⟩⟩, ⟨.polynomial 10, [65, 55, 64, 4, 43], ⟨157, true, (73647/500000)⟩⟩, ⟨.polynomial 12, [15, 57, 78, 66, 31], ⟨15, true, (51341/500000)⟩⟩, ⟨.polynomial 12, [16, 58, 79, 67, 50], ⟨139, true, (105019/1000000)⟩⟩, ⟨.polynomial 65, [6, 59, 0, 7, 30], ⟨189, true, (102831/1000000)⟩⟩, ⟨.polynomial 79, [37, 61, 12, 65, 40], ⟨579, true, (53113/500000)⟩⟩, ⟨.polynomial 13, [18, 63, 22, 71, 44], ⟨48, true, (150383/1000000)⟩⟩, ⟨.polynomial 14, [71, 82, 10, 85, 13, 28, 48], ⟨56, true, (43637/250000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (43637/250000)⟩, ⟨48, true, (150383/1000000)⟩, ⟨579, true, (53113/500000)⟩, ⟨189, true, (102831/1000000)⟩, ⟨139, true, (105019/1000000)⟩, ⟨15, true, (51341/500000)⟩, ⟨157, true, (73647/500000)⟩, ⟨359, true, (277221/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 68, [11, 85, 10, 36, 14, 84, 34], ⟨89, true, (131923/500000)⟩⟩, ⟨.polynomial 80, [66, 17, 10, 41, 65, 18, 53], ⟨789, true, (128477/1000000)⟩⟩, ⟨.polynomial 17, [40, 78, 15, 83, 76, 79, 36], ⟨246, true, (149/1000)⟩⟩, ⟨.polynomial 69, [14, 84, 13, 80, 17, 79, 37], ⟨268, true, (18043/125000)⟩⟩, ⟨.polynomial 81, [23, 8, 16, 25, 40, 78, 38], ⟨49, true, (25999/100000)⟩⟩, ⟨.polynomial 70, [92, 71, 10, 46, 26, 73, 39], ⟨47, true, (31717/250000)⟩⟩, ⟨.polynomial 71, [93, 71, 20, 0, 26, 74, 60], ⟨347, true, (34811/250000)⟩⟩, ⟨.polynomial 27, [52, 13, 86, 78, 89, 75, 42], ⟨257, true, (125537/1000000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (125537/1000000)⟩, ⟨347, true, (34811/250000)⟩, ⟨47, true, (31717/250000)⟩, ⟨49, true, (25999/100000)⟩, ⟨268, true, (18043/125000)⟩, ⟨246, true, (149/1000)⟩, ⟨789, true, (128477/1000000)⟩, ⟨89, true, (131923/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 72, [46, 39, 21, 77, 82, 41, 42], ⟨469, true, (52731/250000)⟩⟩, ⟨.polynomial 73, [20, 78, 19, 42, 23, 40, 43], ⟨689, true, (46733/250000)⟩⟩, ⟨.polynomial 33, [4, 18, 78], ⟨45, true, (191893/500000)⟩⟩, ⟨.polynomial 34, [19, 35, 73], ⟨58, true, (46901/100000)⟩⟩, ⟨.polynomial 76, [9, 87, 3], ⟨249, true, (113231/250000)⟩⟩, ⟨.polynomial 36, [5, 36, 75], ⟨258, true, (107981/250000)⟩⟩, ⟨.polynomial 38, [10, 89, 4], ⟨289, true, (106069/250000)⟩⟩, ⟨.polynomial 39, [8, 86, 83], ⟨345, true, (81311/250000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (81311/250000)⟩, ⟨289, true, (106069/250000)⟩, ⟨258, true, (107981/250000)⟩, ⟨249, true, (113231/250000)⟩, ⟨58, true, (46901/100000)⟩, ⟨45, true, (191893/500000)⟩, ⟨689, true, (46733/250000)⟩, ⟨469, true, (52731/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 77, [50, 23, 60], ⟨139, false, (162911/250000)⟩⟩, ⟨.polynomial 41, [85, 83, 23], ⟨145, true, (166647/500000)⟩⟩, ⟨.polynomial 82, [86, 82, 20], ⟨459, true, (146113/500000)⟩⟩, ⟨.polynomial 42, [25, 81, 41], ⟨158, true, (404897/1000000)⟩⟩, ⟨.polynomial 43, [82, 22, 18], ⟨589, true, (327703/1000000)⟩⟩, ⟨.polynomial 44, [37, 82], ⟨59, true, (121401/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (333353/500000)⟩⟩, ⟨.polynomial 48, [7], ⟨135, false, (168689/250000)⟩⟩]
def state22 : List Endpoint := [⟨135, false, (168689/250000)⟩, ⟨134, false, (333353/500000)⟩, ⟨59, true, (121401/1000000)⟩, ⟨589, true, (327703/1000000)⟩, ⟨158, true, (404897/1000000)⟩, ⟨459, true, (146113/500000)⟩, ⟨145, true, (166647/500000)⟩, ⟨139, false, (162911/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨135, false, (168689/250000)⟩, ⟨134, false, (333353/500000)⟩, ⟨59, true, (121401/1000000)⟩, ⟨589, true, (327703/1000000)⟩, ⟨158, true, (404897/1000000)⟩, ⟨459, true, (146113/500000)⟩, ⟨139, false, (162911/250000)⟩, ⟨289, true, (106069/250000)⟩, ⟨258, true, (107981/250000)⟩, ⟨249, true, (113231/250000)⟩, ⟨58, true, (46901/100000)⟩, ⟨45, true, (191893/500000)⟩, ⟨257, true, (125537/1000000)⟩, ⟨347, true, (34811/250000)⟩, ⟨47, true, (31717/250000)⟩, ⟨49, true, (25999/100000)⟩, ⟨268, true, (18043/125000)⟩, ⟨246, true, (149/1000)⟩, ⟨789, true, (128477/1000000)⟩, ⟨89, true, (131923/500000)⟩, ⟨56, true, (43637/250000)⟩, ⟨48, true, (150383/1000000)⟩, ⟨579, true, (53113/500000)⟩, ⟨189, true, (102831/1000000)⟩, ⟨139, true, (105019/1000000)⟩, ⟨57, true, (81959/500000)⟩, ⟨358, true, (355533/1000000)⟩, ⟨279, true, (70447/200000)⟩, ⟨259, true, (186477/500000)⟩, ⟨38, true, (69051/200000)⟩, ⟨13, true, (304901/1000000)⟩, ⟨79, true, (165953/1000000)⟩, ⟨148, true, (17693/125000)⟩, ⟨247, false, (16597/40000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨345, false, (562142386343/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 38, 39, 40, 44, 45, 51, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [49, 65, 20, 76, 29, 68, 26], ⟨368, true, (10149/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [49, 17, 72, 77, 3, 29, 4], ⟨569, true, (198267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [50, 18, 73, 78, 33, 29, 20], ⟨679, true, (175807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [48, 2, 74, 77, 75, 27, 26], ⟨169, true, (12071/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [48, 60, 29, 18, 33, 65, 30], ⟨378, true, (17527/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [46, 62, 68, 74, 82, 35, 77], ⟨16, true, (23851/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [45, 62, 65, 19, 75, 23, 71], ⟨267, true, (12783/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [45, 57, 2, 66, 82, 17], ⟨57, true, (165341/1000000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (165341/1000000)⟩, ⟨267, true, (12783/125000)⟩, ⟨16, true, (23851/200000)⟩, ⟨378, true, (17527/100000)⟩, ⟨169, true, (12071/125000)⟩, ⟨679, true, (175807/1000000)⟩, ⟨569, true, (198267/1000000)⟩, ⟨368, true, (10149/62500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [46, 58, 3, 67, 81, 10, 27], ⟨79, true, (173983/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [47, 59, 4, 68, 69, 13], ⟨157, true, (18457/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [46, 32, 62, 66, 21, 25], ⟨47, true, (15949/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [47, 33, 63, 67, 32, 21, 30], ⟨78, true, (11801/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [48, 34, 64, 68, 78, 20, 19], ⟨278, true, (22583/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [49, 35, 65, 69, 45, 17, 36], ⟨178, true, (85731/500000)⟩⟩, ⟨.polynomial 50, [88, 8, 72], ⟨13, true, (61051/200000)⟩⟩, ⟨.polynomial 51, [89, 86, 14], ⟨38, true, (10887/31250)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (10887/31250)⟩, ⟨13, true, (61051/200000)⟩, ⟨178, true, (85731/500000)⟩, ⟨278, true, (22583/100000)⟩, ⟨78, true, (11801/50000)⟩, ⟨47, true, (15949/125000)⟩, ⟨157, true, (18457/125000)⟩, ⟨79, true, (173983/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [5, 8, 72], ⟨45, true, (385933/1000000)⟩⟩, ⟨.polynomial 53, [9, 5, 67], ⟨58, true, (494361/1000000)⟩⟩, ⟨.polynomial 78, [30, 5, 68], ⟨258, true, (444367/1000000)⟩⟩, ⟨.polynomial 55, [84, 82, 17], ⟨259, true, (384267/1000000)⟩⟩, ⟨.polynomial 56, [13, 83, 17], ⟨279, true, (371071/1000000)⟩⟩, ⟨.polynomial 2, [80, 16, 71], ⟨358, true, (36127/100000)⟩⟩, ⟨.polynomial 59, [12, 72, 8], ⟨158, true, (206059/500000)⟩⟩, ⟨.polynomial 61, [8, 1, 7, 83, 70], ⟨138, true, (150281/500000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (150281/500000)⟩, ⟨158, true, (206059/500000)⟩, ⟨358, true, (36127/100000)⟩, ⟨279, true, (371071/1000000)⟩, ⟨259, true, (384267/1000000)⟩, ⟨258, true, (444367/1000000)⟩, ⟨58, true, (494361/1000000)⟩, ⟨45, true, (385933/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [90, 76, 33, 77, 57], ⟨489, true, (122361/1000000)⟩⟩, ⟨.polynomial 8, [100, 75, 7, 84, 63], ⟨57, true, (21223/125000)⟩⟩, ⟨.polynomial 10, [86, 76, 85, 3, 64], ⟨157, true, (74461/500000)⟩⟩, ⟨.polynomial 12, [12, 78, 99, 87, 33], ⟨15, true, (4241/40000)⟩⟩, ⟨.polynomial 12, [13, 79, 100, 88, 71], ⟨139, true, (105069/1000000)⟩⟩, ⟨.polynomial 65, [5, 80, 0, 6, 29], ⟨189, true, (52799/500000)⟩⟩, ⟨.polynomial 79, [42, 82, 9, 86, 63], ⟨579, true, (27827/250000)⟩⟩, ⟨.polynomial 13, [15, 84, 19, 92, 66], ⟨48, true, (157683/1000000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (157683/1000000)⟩, ⟨579, true, (27827/250000)⟩, ⟨189, true, (52799/500000)⟩, ⟨139, true, (105069/1000000)⟩, ⟨15, true, (4241/40000)⟩, ⟨157, true, (74461/500000)⟩, ⟨57, true, (21223/125000)⟩, ⟨489, true, (122361/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨48, true, (157683/1000000)⟩, ⟨579, true, (27827/250000)⟩, ⟨189, true, (52799/500000)⟩, ⟨139, true, (105069/1000000)⟩, ⟨15, true, (4241/40000)⟩, ⟨157, true, (74461/500000)⟩, ⟨57, true, (21223/125000)⟩, ⟨489, true, (122361/1000000)⟩, ⟨138, true, (150281/500000)⟩, ⟨158, true, (206059/500000)⟩, ⟨358, true, (36127/100000)⟩, ⟨279, true, (371071/1000000)⟩, ⟨259, true, (384267/1000000)⟩, ⟨258, true, (444367/1000000)⟩, ⟨58, true, (494361/1000000)⟩, ⟨45, true, (385933/1000000)⟩, ⟨38, true, (10887/31250)⟩, ⟨13, true, (61051/200000)⟩, ⟨178, true, (85731/500000)⟩, ⟨278, true, (22583/100000)⟩, ⟨78, true, (11801/50000)⟩, ⟨79, true, (173983/1000000)⟩, ⟨16, true, (23851/200000)⟩, ⟨169, true, (12071/125000)⟩, ⟨569, true, (198267/1000000)⟩, ⟨135, false, (168689/250000)⟩, ⟨134, false, (333353/500000)⟩, ⟨59, true, (121401/1000000)⟩, ⟨589, true, (327703/1000000)⟩, ⟨459, true, (146113/500000)⟩, ⟨257, true, (125537/1000000)⟩, ⟨347, true, (34811/250000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 28, 30, 32, 33, 34, 35, 37, 44, 45, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 83, [65, 53, 13, 59, 37], ⟨248, true, (94173/1000000)⟩⟩, ⟨.polynomial 14, [59, 69, 10, 72, 11, 23, 37], ⟨56, true, (88487/500000)⟩⟩, ⟨.polynomial 80, [53, 14, 9, 32, 52, 15, 40], ⟨789, true, (133947/1000000)⟩⟩, ⟨.polynomial 69, [12, 69, 11, 66, 13, 65, 28], ⟨268, true, (148019/1000000)⟩⟩, ⟨.polynomial 81, [19, 7, 33, 21, 31, 64, 29], ⟨49, true, (6777/25000)⟩⟩, ⟨.polynomial 84, [19, 8, 33, 22, 32, 13, 30], ⟨89, true, (139653/500000)⟩⟩, ⟨.polynomial 70, [78, 58, 10, 37, 23, 60, 31], ⟨47, true, (25869/200000)⟩⟩, ⟨.polynomial 71, [79, 58, 17, 0, 23, 61, 47], ⟨347, true, (141441/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (141441/1000000)⟩, ⟨47, true, (25869/200000)⟩, ⟨89, true, (139653/500000)⟩, ⟨49, true, (6777/25000)⟩, ⟨268, true, (148019/1000000)⟩, ⟨789, true, (133947/1000000)⟩, ⟨56, true, (88487/500000)⟩, ⟨248, true, (94173/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 27, [41, 13, 72, 65, 75, 62, 34], ⟨257, true, (1579/12500)⟩⟩, ⟨.polynomial 73, [18, 64, 17, 33, 19, 32, 34], ⟨689, true, (9841/50000)⟩⟩, ⟨.polynomial 33, [3, 16, 64], ⟨45, true, (392129/1000000)⟩⟩, ⟨.polynomial 34, [17, 31, 59], ⟨58, true, (124701/250000)⟩⟩, ⟨.polynomial 36, [3, 31, 60], ⟨258, true, (8903/20000)⟩⟩, ⟨.polynomial 38, [9, 74, 3], ⟨289, true, (437839/1000000)⟩⟩, ⟨.polynomial 39, [6, 71, 68], ⟨345, true, (327441/1000000)⟩⟩, ⟨.polynomial 41, [69, 67, 20], ⟨145, true, (167461/500000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (167461/500000)⟩, ⟨345, true, (327441/1000000)⟩, ⟨289, true, (437839/1000000)⟩, ⟨258, true, (8903/20000)⟩, ⟨58, true, (124701/250000)⟩, ⟨45, true, (392129/1000000)⟩, ⟨689, true, (9841/50000)⟩, ⟨257, true, (1579/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 82, [70, 66, 17], ⟨459, true, (74327/250000)⟩⟩, ⟨.polynomial 42, [22, 65, 35], ⟨158, true, (51673/125000)⟩⟩, ⟨.polynomial 43, [66, 19, 15], ⟨589, true, (67651/200000)⟩⟩, ⟨.polynomial 44, [31, 66], ⟨59, true, (125083/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (332539/500000)⟩⟩, ⟨.polynomial 48, [6], ⟨135, false, (672559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [69, 85, 20, 95, 38, 87, 32], ⟨368, true, (163579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [69, 19, 91, 96, 3, 35, 4], ⟨569, true, (6387/31250)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (6387/31250)⟩, ⟨368, true, (163579/1000000)⟩, ⟨135, false, (672559/1000000)⟩, ⟨134, false, (332539/500000)⟩, ⟨59, true, (125083/1000000)⟩, ⟨589, true, (67651/200000)⟩, ⟨158, true, (51673/125000)⟩, ⟨459, true, (74327/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [70, 20, 92, 97, 45, 35, 21], ⟨679, true, (92227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [68, 2, 93, 96, 94, 28, 27], ⟨169, true, (24257/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [68, 80, 32, 19, 42, 85, 36], ⟨378, true, (17771/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 82, 88, 93, 101, 44, 96], ⟨16, true, (119299/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [65, 76, 1, 85, 100, 16], ⟨57, true, (170563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [66, 77, 2, 86, 99, 9, 23], ⟨79, true, (44771/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [67, 78, 3, 87, 63, 68, 29], ⟨247, false, (1296/3125)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [68, 79, 4, 88, 97, 94, 27], ⟨267, true, (51321/500000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (51321/500000)⟩, ⟨247, false, (1296/3125)⟩, ⟨79, true, (44771/250000)⟩, ⟨57, true, (170563/1000000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨378, true, (17771/100000)⟩, ⟨169, true, (24257/250000)⟩, ⟨679, true, (92227/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨267, true, (51321/500000)⟩, ⟨247, false, (1296/3125)⟩, ⟨79, true, (44771/250000)⟩, ⟨57, true, (170563/1000000)⟩, ⟨16, true, (119299/1000000)⟩, ⟨378, true, (17771/100000)⟩, ⟨169, true, (24257/250000)⟩, ⟨679, true, (92227/500000)⟩, ⟨569, true, (6387/31250)⟩, ⟨368, true, (163579/1000000)⟩, ⟨135, false, (672559/1000000)⟩, ⟨134, false, (332539/500000)⟩, ⟨59, true, (125083/1000000)⟩, ⟨589, true, (67651/200000)⟩, ⟨158, true, (51673/125000)⟩, ⟨459, true, (74327/250000)⟩, ⟨289, true, (437839/1000000)⟩, ⟨258, true, (8903/20000)⟩, ⟨58, true, (124701/250000)⟩, ⟨45, true, (392129/1000000)⟩, ⟨257, true, (1579/12500)⟩, ⟨89, true, (139653/500000)⟩, ⟨49, true, (6777/25000)⟩, ⟨248, true, (94173/1000000)⟩, ⟨48, true, (157683/1000000)⟩, ⟨579, true, (27827/250000)⟩, ⟨189, true, (52799/500000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 31, 32, 33, 34, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [32, 43, 5, 52, 53, 14], ⟨157, true, (18643/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [31, 26, 46, 50, 20, 23], ⟨47, true, (32861/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [32, 27, 47, 51, 26, 20, 23], ⟨78, true, (62349/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [33, 28, 48, 52, 26, 20, 19], ⟨278, true, (231847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [34, 29, 49, 53, 31, 18, 30], ⟨178, true, (87563/500000)⟩⟩, ⟨.polynomial 50, [71, 9, 56], ⟨13, true, (305299/1000000)⟩⟩, ⟨.polynomial 51, [72, 69, 15], ⟨38, true, (349579/1000000)⟩⟩, ⟨.polynomial 52, [5, 10, 56], ⟨45, true, (395007/1000000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (395007/1000000)⟩, ⟨38, true, (349579/1000000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨178, true, (87563/500000)⟩, ⟨278, true, (231847/1000000)⟩, ⟨78, true, (62349/250000)⟩, ⟨47, true, (32861/250000)⟩, ⟨157, true, (18643/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 53, [11, 5, 51], ⟨58, true, (512959/1000000)⟩⟩, ⟨.polynomial 78, [29, 5, 52], ⟨258, true, (451167/1000000)⟩⟩, ⟨.polynomial 55, [68, 66, 18], ⟨259, true, (24399/62500)⟩⟩, ⟨.polynomial 56, [11, 67, 18], ⟨279, true, (5939/15625)⟩⟩, ⟨.polynomial 2, [64, 17, 55], ⟨358, true, (36371/100000)⟩⟩, ⟨.polynomial 59, [12, 56, 8], ⟨158, true, (41727/100000)⟩⟩, ⟨.polynomial 61, [8, 1, 7, 67, 54], ⟨138, true, (30203/100000)⟩⟩, ⟨.polynomial 85, [7, 60, 37, 64, 45], ⟨47, true, (66007/500000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (66007/500000)⟩, ⟨138, true, (30203/100000)⟩, ⟨158, true, (41727/100000)⟩, ⟨358, true, (36371/100000)⟩, ⟨279, true, (5939/15625)⟩, ⟨259, true, (24399/62500)⟩, ⟨258, true, (451167/1000000)⟩, ⟨58, true, (512959/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [83, 59, 7, 68, 48], ⟨57, true, (173043/1000000)⟩⟩, ⟨.polynomial 10, [70, 60, 69, 3, 49], ⟨157, true, (5993/40000)⟩⟩, ⟨.polynomial 12, [12, 62, 82, 71, 54], ⟨139, true, (4203/40000)⟩⟩, ⟨.polynomial 65, [4, 63, 0, 5, 29], ⟨189, true, (53477/500000)⟩⟩, ⟨.polynomial 79, [40, 65, 8, 69, 21], ⟨579, true, (56781/500000)⟩⟩, ⟨.polynomial 86, [17, 66, 9, 67, 22], ⟨789, true, (68613/500000)⟩⟩, ⟨.polynomial 13, [15, 68, 19, 76, 51], ⟨48, true, (32323/200000)⟩⟩, ⟨.polynomial 83, [83, 71, 13, 77, 55], ⟨248, true, (23841/250000)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (23841/250000)⟩, ⟨48, true, (32323/200000)⟩, ⟨789, true, (68613/500000)⟩, ⟨579, true, (56781/500000)⟩, ⟨189, true, (53477/500000)⟩, ⟨139, true, (4203/40000)⟩, ⟨157, true, (5993/40000)⟩, ⟨57, true, (173043/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 14, [77, 87, 10, 90, 11, 28, 55], ⟨56, true, (178113/1000000)⟩⟩, ⟨.polynomial 69, [11, 86, 10, 83, 12, 82, 35], ⟨268, true, (37439/250000)⟩⟩, ⟨.polynomial 81, [18, 7, 41, 20, 38, 81, 36], ⟨49, true, (27811/100000)⟩⟩, ⟨.polynomial 84, [18, 8, 40, 21, 39, 12, 37], ⟨89, true, (144929/500000)⟩⟩, ⟨.polynomial 71, [95, 74, 15, 12, 21, 77, 63], ⟨347, true, (35761/250000)⟩⟩, ⟨.polynomial 27, [57, 11, 88, 81, 91, 78, 40], ⟨257, true, (126761/1000000)⟩⟩, ⟨.polynomial 73, [16, 80, 15, 38, 17, 36, 40], ⟨689, true, (100977/500000)⟩⟩, ⟨.polynomial 33, [15, 14, 80], ⟨45, true, (398057/1000000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (398057/1000000)⟩, ⟨689, true, (100977/500000)⟩, ⟨257, true, (126761/1000000)⟩, ⟨347, true, (35761/250000)⟩, ⟨89, true, (144929/500000)⟩, ⟨49, true, (27811/100000)⟩, ⟨268, true, (37439/250000)⟩, ⟨56, true, (178113/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (398057/1000000)⟩, ⟨689, true, (100977/500000)⟩, ⟨257, true, (126761/1000000)⟩, ⟨347, true, (35761/250000)⟩, ⟨89, true, (144929/500000)⟩, ⟨49, true, (27811/100000)⟩, ⟨268, true, (37439/250000)⟩, ⟨56, true, (178113/1000000)⟩, ⟨248, true, (23841/250000)⟩, ⟨48, true, (32323/200000)⟩, ⟨789, true, (68613/500000)⟩, ⟨579, true, (56781/500000)⟩, ⟨189, true, (53477/500000)⟩, ⟨139, true, (4203/40000)⟩, ⟨157, true, (5993/40000)⟩, ⟨57, true, (173043/1000000)⟩, ⟨47, true, (66007/500000)⟩, ⟨358, true, (36371/100000)⟩, ⟨279, true, (5939/15625)⟩, ⟨259, true, (24399/62500)⟩, ⟨38, true, (349579/1000000)⟩, ⟨13, true, (305299/1000000)⟩, ⟨178, true, (87563/500000)⟩, ⟨278, true, (231847/1000000)⟩, ⟨78, true, (62349/250000)⟩, ⟨79, true, (44771/250000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750571/1000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 25, 26, 27, 28, 29, 34, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [15, 24, 42], ⟨58, true, (515439/1000000)⟩⟩, ⟨.polynomial 36, [3, 24, 43], ⟨258, true, (56451/125000)⟩⟩, ⟨.polynomial 38, [8, 57, 3], ⟨289, true, (44471/100000)⟩⟩, ⟨.polynomial 39, [6, 54, 51], ⟨345, true, (82261/250000)⟩⟩, ⟨.polynomial 41, [52, 50, 18], ⟨145, true, (13433/40000)⟩⟩, ⟨.polynomial 82, [53, 49, 16], ⟨459, true, (149781/500000)⟩⟩, ⟨.polynomial 42, [20, 48, 28], ⟨158, true, (417951/1000000)⟩⟩, ⟨.polynomial 43, [49, 18, 17], ⟨589, true, (85947/250000)⟩⟩]
def state35 : List Endpoint := [⟨589, true, (85947/250000)⟩, ⟨158, true, (417951/1000000)⟩, ⟨459, true, (149781/500000)⟩, ⟨145, true, (13433/40000)⟩, ⟨345, true, (82261/250000)⟩, ⟨289, true, (44471/100000)⟩, ⟨258, true, (56451/125000)⟩, ⟨58, true, (515439/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [27, 49], ⟨59, true, (5083/40000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (26567/40000)⟩⟩, ⟨.polynomial 48, [6], ⟨135, false, (167739/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [52, 68, 18, 78, 31, 70, 28], ⟨368, true, (164069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [52, 18, 74, 79, 3, 31, 4], ⟨569, true, (207663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [53, 19, 75, 80, 38, 31, 23], ⟨679, true, (47329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [51, 2, 76, 79, 77, 27, 26], ⟨169, true, (389/4000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [51, 63, 30, 31, 35, 68, 32], ⟨378, true, (287/1600)⟩⟩]
def state36 : List Endpoint := [⟨378, true, (287/1600)⟩, ⟨169, true, (389/4000)⟩, ⟨679, true, (47329/250000)⟩, ⟨569, true, (207663/1000000)⟩, ⟨368, true, (164069/1000000)⟩, ⟨135, false, (167739/250000)⟩, ⟨134, false, (26567/40000)⟩, ⟨59, true, (5083/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 65, 71, 76, 84, 37, 79], ⟨16, true, (23861/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [48, 59, 1, 68, 83, 16], ⟨57, true, (86739/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [49, 60, 2, 69, 82, 9, 22], ⟨79, true, (182227/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [50, 61, 3, 70, 46, 51, 27], ⟨247, false, (414511/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [51, 62, 4, 71, 80, 77, 26], ⟨267, true, (51473/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [52, 63, 5, 72, 73, 14], ⟨157, true, (18743/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [51, 33, 66, 70, 22, 27], ⟨47, true, (33503/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [52, 34, 67, 71, 32, 22, 27], ⟨78, true, (128579/500000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (128579/500000)⟩, ⟨47, true, (33503/250000)⟩, ⟨157, true, (18743/125000)⟩, ⟨267, true, (51473/500000)⟩, ⟨247, false, (414511/1000000)⟩, ⟨79, true, (182227/1000000)⟩, ⟨57, true, (86739/500000)⟩, ⟨16, true, (23861/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [53, 35, 68, 72, 32, 22, 21], ⟨278, true, (29401/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [54, 36, 69, 73, 51, 18, 37], ⟨178, true, (176963/1000000)⟩⟩, ⟨.polynomial 50, [91, 9, 76], ⟨13, true, (61061/200000)⟩⟩, ⟨.polynomial 51, [92, 89, 15], ⟨38, true, (350069/1000000)⟩⟩, ⟨.polynomial 52, [5, 10, 76], ⟨45, true, (40049/100000)⟩⟩, ⟨.polynomial 53, [11, 5, 71], ⟨58, true, (130909/250000)⟩⟩, ⟨.polynomial 78, [32, 5, 72], ⟨258, true, (454969/1000000)⟩⟩, ⟨.polynomial 55, [88, 86, 18], ⟨259, true, (393663/1000000)⟩⟩]
def state38 : List Endpoint := [⟨259, true, (393663/1000000)⟩, ⟨258, true, (454969/1000000)⟩, ⟨58, true, (130909/250000)⟩, ⟨45, true, (40049/100000)⟩, ⟨38, true, (350069/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨178, true, (176963/1000000)⟩, ⟨278, true, (29401/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨259, true, (393663/1000000)⟩, ⟨258, true, (454969/1000000)⟩, ⟨58, true, (130909/250000)⟩, ⟨45, true, (40049/100000)⟩, ⟨38, true, (350069/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨178, true, (176963/1000000)⟩, ⟨278, true, (29401/125000)⟩, ⟨78, true, (128579/500000)⟩, ⟨157, true, (18743/125000)⟩, ⟨267, true, (51473/500000)⟩, ⟨247, false, (414511/1000000)⟩, ⟨79, true, (182227/1000000)⟩, ⟨16, true, (23861/200000)⟩, ⟨378, true, (287/1600)⟩, ⟨169, true, (389/4000)⟩, ⟨679, true, (47329/250000)⟩, ⟨569, true, (207663/1000000)⟩, ⟨135, false, (167739/250000)⟩, ⟨134, false, (26567/40000)⟩, ⟨59, true, (5083/40000)⟩, ⟨589, true, (85947/250000)⟩, ⟨459, true, (149781/500000)⟩, ⟨257, true, (126761/1000000)⟩, ⟨49, true, (27811/100000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨15, false, (3287877483/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 34, 37, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [10, 53, 16], ⟨279, true, (192631/500000)⟩⟩, ⟨.polynomial 2, [50, 15, 41], ⟨358, true, (2923/8000)⟩⟩, ⟨.polynomial 59, [11, 42, 8], ⟨158, true, (419907/1000000)⟩⟩, ⟨.polynomial 61, [8, 1, 7, 53, 40], ⟨138, true, (15143/50000)⟩⟩, ⟨.polynomial 85, [7, 46, 28, 50, 32], ⟨47, true, (67247/500000)⟩⟩, ⟨.polynomial 8, [69, 45, 7, 54, 35], ⟨57, true, (87457/500000)⟩⟩, ⟨.polynomial 10, [56, 46, 55, 3, 36], ⟨157, true, (150287/1000000)⟩⟩, ⟨.polynomial 12, [12, 48, 68, 57, 40], ⟨139, true, (26269/250000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (26269/250000)⟩, ⟨157, true, (150287/1000000)⟩, ⟨57, true, (87457/500000)⟩, ⟨47, true, (67247/500000)⟩, ⟨138, true, (15143/50000)⟩, ⟨158, true, (419907/1000000)⟩, ⟨358, true, (2923/8000)⟩, ⟨279, true, (192631/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [4, 49, 0, 5, 26], ⟨189, true, (53869/500000)⟩⟩, ⟨.polynomial 79, [32, 51, 8, 55, 20], ⟨579, true, (114877/1000000)⟩⟩, ⟨.polynomial 86, [17, 52, 9, 53, 21], ⟨789, true, (139209/1000000)⟩⟩, ⟨.polynomial 13, [15, 54, 19, 62, 38], ⟨48, true, (81921/500000)⟩⟩, ⟨.polynomial 83, [69, 57, 13, 63, 42], ⟨248, true, (96031/1000000)⟩⟩, ⟨.polynomial 14, [63, 73, 10, 76, 11, 26, 42], ⟨56, true, (4469/25000)⟩⟩, ⟨.polynomial 69, [11, 72, 10, 69, 12, 68, 32], ⟨268, true, (6033/40000)⟩⟩, ⟨.polynomial 81, [18, 7, 37, 20, 35, 67, 33], ⟨49, true, (140981/500000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (140981/500000)⟩, ⟨268, true, (6033/40000)⟩, ⟨56, true, (4469/25000)⟩, ⟨248, true, (96031/1000000)⟩, ⟨48, true, (81921/500000)⟩, ⟨789, true, (139209/1000000)⟩, ⟨579, true, (114877/1000000)⟩, ⟨189, true, (53869/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 84, [18, 8, 37, 21, 36, 12, 34], ⟨89, true, (147899/500000)⟩⟩, ⟨.polynomial 71, [81, 60, 15, 12, 21, 63, 49], ⟨347, true, (144389/1000000)⟩⟩, ⟨.polynomial 27, [44, 11, 74, 67, 77, 64, 37], ⟨257, true, (127/1000)⟩⟩, ⟨.polynomial 73, [16, 66, 15, 36, 17, 34, 37], ⟨689, true, (204897/1000000)⟩⟩, ⟨.polynomial 33, [15, 14, 66], ⟨45, true, (50301/125000)⟩⟩, ⟨.polynomial 34, [15, 29, 61], ⟨58, true, (32817/62500)⟩⟩, ⟨.polynomial 36, [3, 29, 62], ⟨258, true, (56901/125000)⟩⟩, ⟨.polynomial 38, [8, 76, 3], ⟨289, true, (224361/500000)⟩⟩]
def state41 : List Endpoint := [⟨289, true, (224361/500000)⟩, ⟨258, true, (56901/125000)⟩, ⟨58, true, (32817/62500)⟩, ⟨45, true, (50301/125000)⟩, ⟨689, true, (204897/1000000)⟩, ⟨257, true, (127/1000)⟩, ⟨347, true, (144389/1000000)⟩, ⟨89, true, (147899/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [6, 73, 70], ⟨345, true, (330389/1000000)⟩⟩, ⟨.polynomial 41, [71, 69, 18], ⟨145, true, (336287/1000000)⟩⟩, ⟨.polynomial 82, [72, 68, 16], ⟨459, true, (300877/1000000)⟩⟩, ⟨.polynomial 42, [20, 67, 33], ⟨158, true, (1681/4000)⟩⟩, ⟨.polynomial 43, [68, 18, 17], ⟨589, true, (173543/500000)⟩⟩, ⟨.polynomial 44, [29, 68], ⟨59, true, (64071/500000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (663713/1000000)⟩⟩, ⟨.polynomial 48, [6], ⟨135, false, (669611/1000000)⟩⟩]
def state42 : List Endpoint := [⟨135, false, (669611/1000000)⟩, ⟨134, false, (663713/1000000)⟩, ⟨59, true, (64071/500000)⟩, ⟨589, true, (173543/500000)⟩, ⟨158, true, (1681/4000)⟩, ⟨459, true, (300877/1000000)⟩, ⟨145, true, (336287/1000000)⟩, ⟨345, true, (330389/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [71, 87, 18, 97, 36, 89, 30], ⟨368, true, (164359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [71, 18, 93, 98, 3, 33, 4], ⟨569, true, (52369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [72, 19, 94, 99, 46, 33, 23], ⟨679, true, (19223/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [70, 2, 95, 98, 97, 18], ⟨69, true, (5867/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 3, 96, 99, 97, 28, 27], ⟨169, true, (97379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [71, 83, 31, 32, 41, 88, 35], ⟨378, true, (180739/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [68, 78, 0, 87, 102, 16], ⟨57, true, (87583/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [69, 79, 1, 88, 101, 9, 22], ⟨79, true, (183961/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (183961/1000000)⟩, ⟨57, true, (87583/500000)⟩, ⟨378, true, (180739/1000000)⟩, ⟨169, true, (97379/1000000)⟩, ⟨69, true, (5867/62500)⟩, ⟨679, true, (19223/100000)⟩, ⟨569, true, (52369/250000)⟩, ⟨368, true, (164359/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨79, true, (183961/1000000)⟩, ⟨57, true, (87583/500000)⟩, ⟨378, true, (180739/1000000)⟩, ⟨169, true, (97379/1000000)⟩, ⟨69, true, (5867/62500)⟩, ⟨679, true, (19223/100000)⟩, ⟨569, true, (52369/250000)⟩, ⟨368, true, (164359/1000000)⟩, ⟨135, false, (669611/1000000)⟩, ⟨134, false, (663713/1000000)⟩, ⟨59, true, (64071/500000)⟩, ⟨589, true, (173543/500000)⟩, ⟨158, true, (1681/4000)⟩, ⟨459, true, (300877/1000000)⟩, ⟨289, true, (224361/500000)⟩, ⟨258, true, (56901/125000)⟩, ⟨58, true, (32817/62500)⟩, ⟨45, true, (50301/125000)⟩, ⟨257, true, (127/1000)⟩, ⟨89, true, (147899/500000)⟩, ⟨49, true, (140981/500000)⟩, ⟨268, true, (6033/40000)⟩, ⟨248, true, (96031/1000000)⟩, ⟨48, true, (81921/500000)⟩, ⟨579, true, (114877/1000000)⟩, ⟨189, true, (53869/500000)⟩, ⟨139, true, (26269/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 30, 31, 32, 45, 53, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [34, 43, 2, 52, 30, 35, 22], ⟨247, false, (207197/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [35, 44, 3, 53, 62, 59, 22], ⟨267, true, (103133/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [36, 45, 4, 54, 55, 14], ⟨157, true, (150347/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [35, 27, 48, 52, 20, 23], ⟨47, true, (67819/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [36, 28, 49, 53, 27, 20, 23], ⟨78, true, (65397/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [37, 29, 50, 54, 27, 20, 19], ⟨278, true, (237119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [38, 30, 51, 55, 35, 18, 31], ⟨178, true, (5561/31250)⟩⟩, ⟨.polynomial 51, [72, 70, 14], ⟨38, true, (350359/1000000)⟩⟩]
def state44 : List Endpoint := [⟨38, true, (350359/1000000)⟩, ⟨178, true, (5561/31250)⟩, ⟨278, true, (237119/1000000)⟩, ⟨78, true, (65397/250000)⟩, ⟨47, true, (67819/500000)⟩, ⟨157, true, (150347/1000000)⟩, ⟨267, true, (103133/1000000)⟩, ⟨247, false, (207197/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 87, [73, 12, 58], ⟨39, true, (4373/15625)⟩⟩, ⟨.polynomial 52, [5, 10, 58], ⟨45, true, (100951/250000)⟩⟩, ⟨.polynomial 53, [11, 5, 53], ⟨58, true, (264877/500000)⟩⟩, ⟨.polynomial 78, [29, 5, 54], ⟨258, true, (457119/1000000)⟩⟩, ⟨.polynomial 55, [70, 68, 18], ⟨259, true, (98869/250000)⟩⟩, ⟨.polynomial 56, [11, 69, 18], ⟨279, true, (388363/1000000)⟩⟩, ⟨.polynomial 2, [66, 16, 57], ⟨358, true, (366739/1000000)⟩⟩, ⟨.polynomial 59, [12, 58, 8], ⟨158, true, (421299/1000000)⟩⟩]
def state45 : List Endpoint := [⟨158, true, (421299/1000000)⟩, ⟨358, true, (366739/1000000)⟩, ⟨279, true, (388363/1000000)⟩, ⟨259, true, (98869/250000)⟩, ⟨258, true, (457119/1000000)⟩, ⟨58, true, (264877/500000)⟩, ⟨45, true, (100951/250000)⟩, ⟨39, true, (4373/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 88, [81, 35, 7, 79, 54], ⟨69, true, (47007/500000)⟩⟩, ⟨.polynomial 61, [44, 2, 9, 70, 57], ⟨138, true, (303481/1000000)⟩⟩, ⟨.polynomial 85, [8, 63, 38, 67, 50], ⟨47, true, (27183/200000)⟩⟩, ⟨.polynomial 8, [85, 62, 8, 71, 53], ⟨57, true, (175987/1000000)⟩⟩, ⟨.polynomial 10, [73, 63, 72, 4, 54], ⟨157, true, (150531/1000000)⟩⟩, ⟨.polynomial 65, [3, 65, 47, 5, 29], ⟨189, true, (5413/50000)⟩⟩, ⟨.polynomial 79, [40, 67, 8, 71, 21], ⟨579, true, (115659/1000000)⟩⟩, ⟨.polynomial 86, [17, 68, 9, 69, 22], ⟨789, true, (140373/1000000)⟩⟩]
def state46 : List Endpoint := [⟨789, true, (140373/1000000)⟩, ⟨579, true, (115659/1000000)⟩, ⟨189, true, (5413/50000)⟩, ⟨157, true, (150531/1000000)⟩, ⟨57, true, (175987/1000000)⟩, ⟨47, true, (27183/200000)⟩, ⟨138, true, (303481/1000000)⟩, ⟨69, true, (47007/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 13, [16, 70, 19, 78, 55], ⟨48, true, (33023/200000)⟩⟩, ⟨.polynomial 83, [85, 73, 13, 79, 59], ⟨248, true, (96407/1000000)⟩⟩, ⟨.polynomial 14, [79, 89, 10, 91, 11, 54, 59], ⟨56, true, (179183/1000000)⟩⟩, ⟨.polynomial 69, [11, 88, 9, 85, 12, 84, 35], ⟨268, true, (151597/1000000)⟩⟩, ⟨.polynomial 81, [18, 54, 41, 55, 38, 83, 36], ⟨49, true, (142173/500000)⟩⟩, ⟨.polynomial 84, [18, 55, 40, 56, 39, 11, 37], ⟨89, true, (299457/1000000)⟩⟩, ⟨.polynomial 71, [96, 76, 15, 11, 22, 79, 66], ⟨347, true, (36307/250000)⟩⟩, ⟨.polynomial 27, [61, 10, 90, 83, 93, 80, 40], ⟨257, true, (31781/250000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (31781/250000)⟩, ⟨347, true, (36307/250000)⟩, ⟨89, true, (299457/1000000)⟩, ⟨49, true, (142173/500000)⟩, ⟨268, true, (151597/1000000)⟩, ⟨56, true, (179183/1000000)⟩, ⟨248, true, (96407/1000000)⟩, ⟨48, true, (33023/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [16, 82, 14, 38, 17, 35, 40], ⟨689, true, (3231/15625)⟩⟩, ⟨.polynomial 89, [98, 16, 83], ⟨39, true, (140007/500000)⟩⟩, ⟨.polynomial 33, [15, 14, 83], ⟨45, true, (202451/500000)⟩⟩, ⟨.polynomial 34, [15, 30, 78], ⟨58, true, (21223/40000)⟩⟩, ⟨.polynomial 36, [4, 30, 79], ⟨258, true, (457243/1000000)⟩⟩, ⟨.polynomial 38, [9, 93, 4], ⟨289, true, (451381/1000000)⟩⟩, ⟨.polynomial 39, [7, 90, 87], ⟨345, true, (82807/250000)⟩⟩, ⟨.polynomial 41, [88, 86, 18], ⟨145, true, (336531/1000000)⟩⟩]
def state48 : List Endpoint := [⟨145, true, (336531/1000000)⟩, ⟨345, true, (82807/250000)⟩, ⟨289, true, (451381/1000000)⟩, ⟨258, true, (457243/1000000)⟩, ⟨58, true, (21223/40000)⟩, ⟨45, true, (202451/500000)⟩, ⟨39, true, (140007/500000)⟩, ⟨689, true, (3231/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨145, true, (336531/1000000)⟩, ⟨345, true, (82807/250000)⟩, ⟨289, true, (451381/1000000)⟩, ⟨258, true, (457243/1000000)⟩, ⟨58, true, (21223/40000)⟩, ⟨45, true, (202451/500000)⟩, ⟨39, true, (140007/500000)⟩, ⟨257, true, (31781/250000)⟩, ⟨89, true, (299457/1000000)⟩, ⟨49, true, (142173/500000)⟩, ⟨268, true, (151597/1000000)⟩, ⟨56, true, (179183/1000000)⟩, ⟨248, true, (96407/1000000)⟩, ⟨48, true, (33023/200000)⟩, ⟨789, true, (140373/1000000)⟩, ⟨579, true, (115659/1000000)⟩, ⟨189, true, (5413/50000)⟩, ⟨157, true, (150531/1000000)⟩, ⟨57, true, (175987/1000000)⟩, ⟨47, true, (27183/200000)⟩, ⟨358, true, (366739/1000000)⟩, ⟨279, true, (388363/1000000)⟩, ⟨259, true, (98869/250000)⟩, ⟨38, true, (350359/1000000)⟩, ⟨178, true, (5561/31250)⟩, ⟨79, true, (183961/1000000)⟩, ⟨139, true, (26269/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 32, 33, 40, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [49, 45, 15], ⟨459, true, (301659/1000000)⟩⟩, ⟨.polynomial 42, [18, 44, 25], ⟨158, true, (421483/1000000)⟩⟩, ⟨.polynomial 43, [45, 17, 16], ⟨589, true, (43629/125000)⟩⟩, ⟨.polynomial 44, [25, 45], ⟨59, true, (32183/250000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (663469/1000000)⟩⟩, ⟨.polynomial 48, [6], ⟨135, false, (167193/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [48, 64, 17, 73, 29, 66, 26], ⟨368, true, (82291/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [48, 17, 70, 74, 3, 29, 4], ⟨569, true, (210499/1000000)⟩⟩]
def state49 : List Endpoint := [⟨569, true, (210499/1000000)⟩, ⟨368, true, (82291/500000)⟩, ⟨135, false, (167193/250000)⟩, ⟨134, false, (663469/1000000)⟩, ⟨59, true, (32183/250000)⟩, ⟨589, true, (43629/125000)⟩, ⟨158, true, (421483/1000000)⟩, ⟨459, true, (301659/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [49, 18, 71, 75, 33, 29, 22], ⟨679, true, (38787/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [47, 2, 72, 74, 15, 17], ⟨69, true, (18927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [48, 3, 73, 75, 74, 36, 26], ⟨169, true, (12183/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [48, 60, 29, 30, 34, 65, 31], ⟨378, true, (22701/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [46, 55, 0, 64, 78, 16], ⟨57, true, (176131/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [47, 56, 1, 65, 19, 9, 21], ⟨79, true, (185163/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [48, 57, 2, 66, 44, 49, 26], ⟨247, false, (51791/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [49, 58, 3, 67, 76, 73, 25], ⟨267, true, (103269/1000000)⟩⟩]
def state50 : List Endpoint := [⟨267, true, (103269/1000000)⟩, ⟨247, false, (51791/125000)⟩, ⟨79, true, (185163/1000000)⟩, ⟨57, true, (176131/1000000)⟩, ⟨378, true, (22701/125000)⟩, ⟨169, true, (12183/125000)⟩, ⟨69, true, (18927/200000)⟩, ⟨679, true, (38787/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [50, 59, 4, 68, 69, 14], ⟨157, true, (150563/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [49, 32, 62, 66, 22, 26], ⟨47, true, (27321/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [50, 33, 63, 67, 31, 22, 26], ⟨78, true, (264173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [51, 34, 64, 68, 31, 22, 21], ⟨278, true, (59569/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [52, 35, 65, 69, 49, 18, 36], ⟨178, true, (178543/1000000)⟩⟩, ⟨.polynomial 51, [86, 84, 14], ⟨38, true, (175291/500000)⟩⟩, ⟨.polynomial 87, [87, 12, 72], ⟨39, true, (56127/200000)⟩⟩, ⟨.polynomial 52, [5, 10, 72], ⟨45, true, (50717/125000)⟩⟩]
def state51 : List Endpoint := [⟨45, true, (50717/125000)⟩, ⟨39, true, (56127/200000)⟩, ⟨38, true, (175291/500000)⟩, ⟨178, true, (178543/1000000)⟩, ⟨278, true, (59569/250000)⟩, ⟨78, true, (264173/1000000)⟩, ⟨47, true, (27321/200000)⟩, ⟨157, true, (150563/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [11, 5, 67], ⟨58, true, (66663/125000)⟩⟩, ⟨.polynomial 78, [32, 5, 68], ⟨258, true, (573/1250)⟩⟩, ⟨.polynomial 55, [84, 82, 18], ⟨259, true, (396499/1000000)⟩⟩, ⟨.polynomial 56, [11, 83, 18], ⟨279, true, (97551/250000)⟩⟩, ⟨.polynomial 2, [80, 16, 71], ⟨358, true, (45951/125000)⟩⟩, ⟨.polynomial 59, [12, 72, 8], ⟨158, true, (211053/500000)⟩⟩, ⟨.polynomial 88, [95, 38, 7, 93, 68], ⟨69, true, (5921/62500)⟩⟩, ⟨.polynomial 61, [58, 2, 9, 84, 71], ⟨138, true, (37987/125000)⟩⟩]
def state52 : List Endpoint := [⟨138, true, (37987/125000)⟩, ⟨69, true, (5921/62500)⟩, ⟨158, true, (211053/500000)⟩, ⟨358, true, (45951/125000)⟩, ⟨279, true, (97551/250000)⟩, ⟨259, true, (396499/1000000)⟩, ⟨258, true, (573/1250)⟩, ⟨58, true, (66663/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨138, true, (37987/125000)⟩, ⟨69, true, (5921/62500)⟩, ⟨158, true, (211053/500000)⟩, ⟨358, true, (45951/125000)⟩, ⟨279, true, (97551/250000)⟩, ⟨259, true, (396499/1000000)⟩, ⟨258, true, (573/1250)⟩, ⟨58, true, (66663/125000)⟩, ⟨45, true, (50717/125000)⟩, ⟨38, true, (175291/500000)⟩, ⟨178, true, (178543/1000000)⟩, ⟨278, true, (59569/250000)⟩, ⟨78, true, (264173/1000000)⟩, ⟨247, false, (51791/125000)⟩, ⟨79, true, (185163/1000000)⟩, ⟨169, true, (12183/125000)⟩, ⟨569, true, (210499/1000000)⟩, ⟨135, false, (167193/250000)⟩, ⟨134, false, (663469/1000000)⟩, ⟨59, true, (32183/250000)⟩, ⟨589, true, (43629/125000)⟩, ⟨459, true, (301659/1000000)⟩, ⟨257, true, (31781/250000)⟩, ⟨49, true, (142173/500000)⟩, ⟨139, true, (26269/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (56945653353/100000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 18, 21, 24, 26, 27, 28, 29, 31, 39, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 85, [8, 43, 23, 47, 30], ⟨47, true, (13677/100000)⟩⟩, ⟨.polynomial 8, [65, 42, 8, 51, 33], ⟨57, true, (176609/1000000)⟩⟩, ⟨.polynomial 10, [53, 43, 52, 4, 34], ⟨157, true, (9417/62500)⟩⟩, ⟨.polynomial 65, [3, 45, 27, 5, 20], ⟨189, true, (5429/50000)⟩⟩, ⟨.polynomial 79, [26, 47, 8, 51, 17], ⟨579, true, (116119/1000000)⟩⟩, ⟨.polynomial 86, [16, 48, 9, 49, 18], ⟨789, true, (35267/250000)⟩⟩, ⟨.polynomial 13, [15, 50, 18, 58, 35], ⟨48, true, (165873/1000000)⟩⟩, ⟨.polynomial 83, [65, 53, 13, 59, 39], ⟨248, true, (12079/125000)⟩⟩]
def state53 : List Endpoint := [⟨248, true, (12079/125000)⟩, ⟨48, true, (165873/1000000)⟩, ⟨789, true, (35267/250000)⟩, ⟨579, true, (116119/1000000)⟩, ⟨189, true, (5429/50000)⟩, ⟨157, true, (9417/62500)⟩, ⟨57, true, (176609/1000000)⟩, ⟨47, true, (13677/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 14, [59, 69, 10, 71, 11, 34, 39], ⟨56, true, (89721/500000)⟩⟩, ⟨.polynomial 69, [11, 68, 9, 65, 12, 64, 26], ⟨268, true, (76039/500000)⟩⟩, ⟨.polynomial 81, [18, 34, 31, 35, 29, 63, 27], ⟨49, true, (285749/1000000)⟩⟩, ⟨.polynomial 84, [18, 35, 31, 36, 30, 11, 28], ⟨89, true, (301627/1000000)⟩⟩, ⟨.polynomial 71, [76, 56, 15, 11, 21, 59, 46], ⟨347, true, (36437/250000)⟩⟩, ⟨.polynomial 27, [41, 10, 70, 63, 73, 60, 31], ⟨257, true, (127191/1000000)⟩⟩, ⟨.polynomial 73, [16, 62, 14, 30, 17, 29, 31], ⟨689, true, (51981/250000)⟩⟩, ⟨.polynomial 89, [78, 16, 63], ⟨39, true, (8773/31250)⟩⟩]
def state54 : List Endpoint := [⟨39, true, (8773/31250)⟩, ⟨689, true, (51981/250000)⟩, ⟨257, true, (127191/1000000)⟩, ⟨347, true, (36437/250000)⟩, ⟨89, true, (301627/1000000)⟩, ⟨49, true, (285749/1000000)⟩, ⟨268, true, (76039/500000)⟩, ⟨56, true, (89721/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 33, [15, 14, 63], ⟨45, true, (406379/1000000)⟩⟩, ⟨.polynomial 34, [15, 29, 58], ⟨58, true, (266891/500000)⟩⟩, ⟨.polynomial 36, [4, 29, 59], ⟨258, true, (458467/1000000)⟩⟩, ⟨.polynomial 38, [9, 73, 4], ⟨289, true, (226501/500000)⟩⟩, ⟨.polynomial 39, [7, 70, 67], ⟨345, true, (82937/250000)⟩⟩, ⟨.polynomial 41, [68, 66, 18], ⟨145, true, (10521/31250)⟩⟩, ⟨.polynomial 82, [69, 65, 17], ⟨459, true, (302119/1000000)⟩⟩, ⟨.polynomial 42, [20, 64, 33], ⟨158, true, (84443/200000)⟩⟩]
def state55 : List Endpoint := [⟨158, true, (84443/200000)⟩, ⟨459, true, (302119/1000000)⟩, ⟨145, true, (10521/31250)⟩, ⟨345, true, (82937/250000)⟩, ⟨289, true, (226501/500000)⟩, ⟨258, true, (458467/1000000)⟩, ⟨58, true, (266891/500000)⟩, ⟨45, true, (406379/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 43, [65, 19, 18], ⟨589, true, (350187/1000000)⟩⟩, ⟨.polynomial 44, [30, 65], ⟨59, true, (25813/200000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (20729/31250)⟩⟩, ⟨.polynomial 48, [6], ⟨135, false, (167063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [68, 84, 19, 93, 37, 86, 31], ⟨368, true, (164729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [68, 19, 90, 94, 3, 34, 4], ⟨569, true, (105543/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 20, 91, 95, 44, 34, 24], ⟨679, true, (194999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 2, 92, 94, 93, 55, 27], ⟨169, true, (24379/250000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (24379/250000)⟩, ⟨679, true, (194999/1000000)⟩, ⟨569, true, (105543/500000)⟩, ⟨368, true, (164729/1000000)⟩, ⟨135, false, (167063/250000)⟩, ⟨134, false, (20729/31250)⟩, ⟨59, true, (25813/200000)⟩, ⟨589, true, (350187/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [67, 79, 30, 31, 41, 84, 35], ⟨378, true, (182149/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [65, 74, 0, 83, 97, 15], ⟨57, true, (176693/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [66, 75, 1, 84, 18, 8, 22], ⟨79, true, (92943/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [67, 76, 2, 85, 63, 68, 27], ⟨247, false, (414289/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [68, 77, 3, 86, 95, 92, 26], ⟨267, true, (103353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [69, 78, 4, 87, 88, 13], ⟨157, true, (150691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [68, 33, 81, 85, 21, 27], ⟨47, true, (17147/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [69, 34, 82, 86, 32, 21, 27], ⟨78, true, (8303/31250)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (8303/31250)⟩, ⟨47, true, (17147/125000)⟩, ⟨157, true, (150691/1000000)⟩, ⟨267, true, (103353/1000000)⟩, ⟨247, false, (414289/1000000)⟩, ⟨79, true, (92943/500000)⟩, ⟨57, true, (176693/1000000)⟩, ⟨378, true, (182149/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨78, true, (8303/31250)⟩, ⟨47, true, (17147/125000)⟩, ⟨157, true, (150691/1000000)⟩, ⟨267, true, (103353/1000000)⟩, ⟨247, false, (414289/1000000)⟩, ⟨79, true, (92943/500000)⟩, ⟨57, true, (176693/1000000)⟩, ⟨378, true, (182149/1000000)⟩, ⟨169, true, (24379/250000)⟩, ⟨679, true, (194999/1000000)⟩, ⟨569, true, (105543/500000)⟩, ⟨368, true, (164729/1000000)⟩, ⟨135, false, (167063/250000)⟩, ⟨134, false, (20729/31250)⟩, ⟨59, true, (25813/200000)⟩, ⟨589, true, (350187/1000000)⟩, ⟨158, true, (84443/200000)⟩, ⟨459, true, (302119/1000000)⟩, ⟨289, true, (226501/500000)⟩, ⟨258, true, (458467/1000000)⟩, ⟨257, true, (127191/1000000)⟩, ⟨49, true, (285749/1000000)⟩, ⟨248, true, (12079/125000)⟩, ⟨579, true, (116119/1000000)⟩, ⟨189, true, (5429/50000)⟩, ⟨139, true, (26269/250000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21894475401/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (1179631263/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 26, 29, 32, 35, 36, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [31, 23, 43, 47, 22, 19, 18], ⟨278, true, (3734/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [32, 24, 44, 48, 29, 17, 25], ⟨178, true, (89449/500000)⟩⟩, ⟨.polynomial 51, [65, 63, 13], ⟨38, true, (350729/1000000)⟩⟩, ⟨.polynomial 52, [4, 9, 50], ⟨45, true, (406869/1000000)⟩⟩, ⟨.polynomial 53, [10, 4, 45], ⟨58, true, (535389/1000000)⟩⟩, ⟨.polynomial 78, [25, 4, 46], ⟨258, true, (459167/1000000)⟩⟩, ⟨.polynomial 55, [62, 60, 16], ⟨259, true, (198543/500000)⟩⟩, ⟨.polynomial 56, [10, 61, 16], ⟨279, true, (48919/125000)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (48919/125000)⟩, ⟨259, true, (198543/500000)⟩, ⟨258, true, (459167/1000000)⟩, ⟨58, true, (535389/1000000)⟩, ⟨45, true, (406869/1000000)⟩, ⟨38, true, (350729/1000000)⟩, ⟨178, true, (89449/500000)⟩, ⟨278, true, (3734/15625)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 2, [58, 15, 49], ⟨358, true, (368149/1000000)⟩⟩, ⟨.polynomial 59, [11, 50, 7], ⟨158, true, (422589/1000000)⟩⟩, ⟨.polynomial 61, [36, 1, 7, 61, 48], ⟨138, true, (304159/1000000)⟩⟩, ⟨.polynomial 85, [7, 54, 32, 58, 42], ⟨47, true, (137273/1000000)⟩⟩, ⟨.polynomial 8, [76, 53, 7, 62, 45], ⟨57, true, (88487/500000)⟩⟩, ⟨.polynomial 10, [64, 54, 63, 3, 46], ⟨157, true, (150757/1000000)⟩⟩, ⟨.polynomial 65, [3, 56, 39, 4, 26], ⟨189, true, (108777/1000000)⟩⟩, ⟨.polynomial 79, [35, 58, 7, 62, 19], ⟨579, true, (116403/1000000)⟩⟩]
def state59 : List Endpoint := [⟨579, true, (116403/1000000)⟩, ⟨189, true, (108777/1000000)⟩, ⟨157, true, (150757/1000000)⟩, ⟨57, true, (88487/500000)⟩, ⟨47, true, (137273/1000000)⟩, ⟨138, true, (304159/1000000)⟩, ⟨158, true, (422589/1000000)⟩, ⟨358, true, (368149/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 86, [15, 59, 8, 60, 20], ⟨789, true, (17687/125000)⟩⟩, ⟨.polynomial 13, [14, 61, 17, 69, 47], ⟨48, true, (166323/1000000)⟩⟩, ⟨.polynomial 83, [76, 64, 12, 70, 51], ⟨248, true, (48383/500000)⟩⟩, ⟨.polynomial 14, [70, 80, 9, 82, 10, 46, 51], ⟨56, true, (179601/1000000)⟩⟩, ⟨.polynomial 69, [10, 79, 9, 76, 11, 75, 32], ⟨268, true, (1219/8000)⟩⟩, ⟨.polynomial 81, [17, 46, 38, 47, 35, 74, 33], ⟨49, true, (143289/500000)⟩⟩, ⟨.polynomial 84, [17, 47, 37, 48, 36, 11, 34], ⟨89, true, (302919/1000000)⟩⟩, ⟨.polynomial 71, [87, 67, 14, 11, 20, 70, 58], ⟨347, true, (146061/1000000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (146061/1000000)⟩, ⟨89, true, (302919/1000000)⟩, ⟨49, true, (143289/500000)⟩, ⟨268, true, (1219/8000)⟩, ⟨56, true, (179601/1000000)⟩, ⟨248, true, (48383/500000)⟩, ⟨48, true, (166323/1000000)⟩, ⟨789, true, (17687/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 27, [53, 10, 81, 74, 84, 71, 37], ⟨257, true, (127231/1000000)⟩⟩, ⟨.polynomial 73, [15, 73, 14, 35, 16, 33, 37], ⟨689, true, (208611/1000000)⟩⟩, ⟨.polynomial 33, [14, 13, 73], ⟨45, true, (407247/1000000)⟩⟩, ⟨.polynomial 34, [14, 27, 68], ⟨58, true, (53567/100000)⟩⟩, ⟨.polynomial 36, [3, 27, 69], ⟨258, true, (459207/1000000)⟩⟩, ⟨.polynomial 38, [8, 83, 3], ⟨289, true, (226993/500000)⟩⟩, ⟨.polynomial 39, [6, 80, 77], ⟨345, true, (332061/1000000)⟩⟩, ⟨.polynomial 42, [17, 72, 29], ⟨158, true, (84531/200000)⟩⟩]
def state61 : List Endpoint := [⟨158, true, (84531/200000)⟩, ⟨345, true, (332061/1000000)⟩, ⟨289, true, (226993/500000)⟩, ⟨258, true, (459207/1000000)⟩, ⟨58, true, (53567/100000)⟩, ⟨45, true, (407247/1000000)⟩, ⟨689, true, (208611/1000000)⟩, ⟨257, true, (127231/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨158, true, (84531/200000)⟩, ⟨345, true, (332061/1000000)⟩, ⟨289, true, (226993/500000)⟩, ⟨258, true, (459207/1000000)⟩, ⟨58, true, (53567/100000)⟩, ⟨45, true, (407247/1000000)⟩, ⟨257, true, (127231/1000000)⟩, ⟨89, true, (302919/1000000)⟩, ⟨49, true, (143289/500000)⟩, ⟨268, true, (1219/8000)⟩, ⟨56, true, (179601/1000000)⟩, ⟨248, true, (48383/500000)⟩, ⟨48, true, (166323/1000000)⟩, ⟨789, true, (17687/125000)⟩, ⟨579, true, (116403/1000000)⟩, ⟨189, true, (108777/1000000)⟩, ⟨57, true, (88487/500000)⟩, ⟨47, true, (137273/1000000)⟩, ⟨358, true, (368149/1000000)⟩, ⟨279, true, (48919/125000)⟩, ⟨259, true, (198543/500000)⟩, ⟨38, true, (350729/1000000)⟩, ⟨79, true, (92943/500000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨234, true, (6039/62500)⟩, ⟨378, false, (172337/500000)⟩, ⟨459, false, (93847164737/200000000000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨35, false, (874203/1000000)⟩, ⟨28, false, (30467356629/55000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 29, 37, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [37, 14, 13], ⟨589, true, (350899/1000000)⟩⟩, ⟨.polynomial 44, [21, 37], ⟨59, true, (16157/125000)⟩⟩, ⟨.polynomial 48, [3], ⟨135, false, (667939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [39, 52, 13, 60, 24, 53, 21], ⟨368, true, (82411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [39, 13, 57, 61, 2, 24, 3], ⟨569, true, (21143/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [40, 14, 58, 62, 27, 24, 18], ⟨679, true, (195653/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 48, 22, 23, 27, 52, 24], ⟨378, true, (182477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [36, 44, 0, 51, 63, 11], ⟨57, true, (177023/1000000)⟩⟩]
def state62 : List Endpoint := [⟨57, true, (177023/1000000)⟩, ⟨378, true, (182477/1000000)⟩, ⟨679, true, (195653/1000000)⟩, ⟨569, true, (21143/100000)⟩, ⟨368, true, (82411/500000)⟩, ⟨135, false, (667939/1000000)⟩, ⟨59, true, (16157/125000)⟩, ⟨589, true, (350899/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [37, 45, 1, 52, 34, 38, 19], ⟨247, false, (82853/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [38, 46, 2, 53, 60, 58, 18], ⟨267, true, (20681/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [39, 47, 3, 54, 55, 10], ⟨157, true, (9423/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [39, 25, 50, 53, 16, 19], ⟨47, true, (17189/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [40, 26, 51, 54, 24, 16, 19], ⟨78, true, (133299/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [41, 27, 52, 55, 24, 16, 15], ⟨278, true, (119699/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [42, 28, 53, 56, 39, 14, 29], ⟨178, true, (89557/500000)⟩⟩, ⟨.polynomial 51, [70, 68, 11], ⟨38, true, (175411/500000)⟩⟩]
def state63 : List Endpoint := [⟨38, true, (175411/500000)⟩, ⟨178, true, (89557/500000)⟩, ⟨278, true, (119699/500000)⟩, ⟨78, true, (133299/500000)⟩, ⟨47, true, (17189/125000)⟩, ⟨157, true, (9423/62500)⟩, ⟨267, true, (20681/200000)⟩, ⟨247, false, (82853/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 52, [4, 8, 58], ⟨45, true, (81507/200000)⟩⟩, ⟨.polynomial 53, [9, 4, 54], ⟨58, true, (536621/1000000)⟩⟩, ⟨.polynomial 55, [67, 65, 13], ⟨259, true, (39743/100000)⟩⟩, ⟨.polynomial 56, [9, 66, 13], ⟨279, true, (196029/500000)⟩⟩, ⟨.polynomial 2, [64, 13, 57], ⟨358, true, (368477/1000000)⟩⟩, ⟨.polynomial 59, [10, 58, 6], ⟨158, true, (211441/500000)⟩⟩, ⟨.polynomial 61, [45, 1, 6, 67, 56], ⟨138, true, (951/3125)⟩⟩, ⟨.polynomial 85, [6, 62, 31, 65, 51], ⟨47, true, (137569/1000000)⟩⟩]
def state64 : List Endpoint := [⟨47, true, (137569/1000000)⟩, ⟨138, true, (951/3125)⟩, ⟨158, true, (211441/500000)⟩, ⟨358, true, (368477/1000000)⟩, ⟨279, true, (196029/500000)⟩, ⟨259, true, (39743/100000)⟩, ⟨58, true, (536621/1000000)⟩, ⟨45, true, (81507/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨47, true, (137569/1000000)⟩, ⟨138, true, (951/3125)⟩, ⟨158, true, (211441/500000)⟩, ⟨358, true, (368477/1000000)⟩, ⟨279, true, (196029/500000)⟩, ⟨259, true, (39743/100000)⟩, ⟨58, true, (536621/1000000)⟩, ⟨38, true, (175411/500000)⟩, ⟨178, true, (89557/500000)⟩, ⟨278, true, (119699/500000)⟩, ⟨78, true, (133299/500000)⟩, ⟨247, false, (82853/200000)⟩, ⟨135, false, (667939/1000000)⟩, ⟨257, true, (127231/1000000)⟩, ⟨13, true, (61061/200000)⟩, ⟨16, true, (23861/200000)⟩, ⟨148, true, (17693/125000)⟩, ⟨378, false, (172337/500000)⟩, ⟨358, false, (29187036317/55000000000)⟩, ⟨58, false, (871406885147/1000000000000)⟩, ⟨13, false, (3287877483/5000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4376577059/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (47445780491/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 21, 30, 47, 48, 49, 51, 53, 55, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 8, [39, 21, 6, 28, 18], ⟨57, true, (17719/100000)⟩⟩, ⟨.polynomial 10, [30, 22, 29, 3, 19], ⟨157, true, (18851/125000)⟩⟩, ⟨.polynomial 79, [15, 25, 6, 28, 13], ⟨579, true, (116577/1000000)⟩⟩, ⟨.polynomial 86, [12, 26, 7, 27, 14], ⟨789, true, (70879/500000)⟩⟩, ⟨.polynomial 13, [11, 28, 14, 34, 21], ⟨48, true, (2603/15625)⟩⟩, ⟨.polynomial 69, [7, 39, 6, 38, 8, 37, 17], ⟨268, true, (38139/250000)⟩⟩, ⟨.polynomial 71, [45, 30, 9, 6, 13, 32, 25], ⟨347, true, (18281/125000)⟩⟩, ⟨.polynomial 90, [47, 43, 1], ⟨28, true, (84639/250000)⟩⟩]
def state65 : List Endpoint := [⟨28, true, (84639/250000)⟩, ⟨347, true, (18281/125000)⟩, ⟨268, true, (38139/250000)⟩, ⟨48, true, (2603/15625)⟩, ⟨789, true, (70879/500000)⟩, ⟨579, true, (116577/1000000)⟩, ⟨157, true, (18851/125000)⟩, ⟨57, true, (17719/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 34, [7, 18, 29], ⟨58, true, (134197/250000)⟩⟩, ⟨.polynomial 39, [2, 37, 35], ⟨345, true, (41531/125000)⟩⟩, ⟨.polynomial 41, [36, 35, 8], ⟨145, true, (42101/125000)⟩⟩, ⟨.polynomial 82, [37, 34, 8], ⟨459, true, (302577/1000000)⟩⟩, ⟨.polynomial 42, [10, 33, 20], ⟨158, true, (211461/500000)⟩⟩, ⟨.polynomial 43, [34, 10, 9], ⟨589, true, (70267/200000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (82899/125000)⟩⟩, ⟨.polynomial 48, [5], ⟨135, false, (83469/125000)⟩⟩]
def state66 : List Endpoint := [⟨135, false, (83469/125000)⟩, ⟨134, false, (82899/125000)⟩, ⟨589, true, (70267/200000)⟩, ⟨158, true, (211461/500000)⟩, ⟨459, true, (302577/1000000)⟩, ⟨145, true, (42101/125000)⟩, ⟨345, true, (41531/125000)⟩, ⟨58, true, (134197/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [36, 43, 31, 54, 11, 46, 32], ⟨468, true, (110273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [37, 44, 32, 55, 16, 45, 15], ⟨567, true, (56541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [38, 45, 33, 56, 9, 21, 5], ⟨568, true, (399981/1000000)⟩⟩]
def state67 : List Endpoint := [⟨568, true, (399981/1000000)⟩, ⟨567, true, (56541/500000)⟩, ⟨468, true, (110273/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-175411/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-61061/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-39743/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-368477/1000000),[])]
def factor6 : Polynomial := [((83469/125000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((82899/125000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((83469/125000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-70267/200000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((697423/1000000),[]), (1,[3, 12])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-110273/1000000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-56541/500000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-399981/1000000),[])]
def factor24 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[0])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
def factor33 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-84639/250000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-116577/1000000),[])]
def factor37 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
def factor39 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (175411/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((175411/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (61061/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((61061/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (39743/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((39743/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨358, true, (368477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((368477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (41531/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((41531/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (82899/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((82899/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (83469/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((83469/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (70267/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((70267/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (302577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((302577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (110273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((110273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (56541/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((56541/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (399981/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((399981/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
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
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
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
  · have he := hb (⟨28, true, (84639/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((84639/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (116577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((116577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.2
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1
    change 0 ≤ (1-(X 3).2)*(X 3).1 at hExtra
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t7
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((151339/500000),(76997/200000)), ((17759/100000),(354093/1000000)), ((596393/1000000),(665267/1000000)), ((505861/1000000),(24173/40000)), ((143883/250000),(17293/25000)), ((46503/62500),(165271/200000)), ((249147/1000000),(13681/31250)), ((27819/125000),(23223/62500)), ((80263/125000),(92037/125000)), ((32303/50000),(811031/1000000)), ((478439/500000),1), ((275439/1000000),(373903/1000000)), ((17759/100000),(269977/1000000)), ((106447/125000),1)]

def box0 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(555747/1000000)), ((264991/500000),(200281/250000)), ((53059/125000),(874203/1000000)), ((15827/31250),(874203/1000000)), ((132783/250000),(8761/10000)), ((27079/125000),(305211/500000)), ((1239/10000),(231809/500000)), ((52461/125000),(220/251)), ((132659/250000),(220/251)), ((741031/1000000),1), ((97337/500000),(31657/55000)), ((7727/62500),(476773/1000000)), ((703799/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(97337/500000)⟩, ⟨1,0,false,(263431/500000)⟩, ⟨2,1,false,(555747/1000000)⟩, ⟨3,4,true,(15827/31250)⟩, ⟨3,12,false,(476773/1000000)⟩, ⟨4,2,false,(863141/1000000)⟩, ⟨4,10,true,(741031/1000000)⟩, ⟨5,2,false,(200281/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(555747/1000000)), ((264991/500000),(200281/250000)), ((53059/125000),(39951/62500)), ((15827/31250),(197343/250000)), ((132783/250000),(8761/10000)), ((27079/125000),(305211/500000)), ((1239/10000),(231809/500000)), ((52461/125000),(220/251)), ((132659/250000),(220/251)), ((442461/500000),1), ((97337/500000),(565977/1000000)), ((7727/62500),(93009/250000)), ((703799/1000000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(442461/500000)⟩, ⟨6,4,false,(17091/20000)⟩, ⟨7,3,false,(780311/1000000)⟩, ⟨8,4,false,(197343/250000)⟩, ⟨9,11,false,(565977/1000000)⟩, ⟨9,12,false,(215289/500000)⟩, ⟨10,3,false,(39951/62500)⟩, ⟨10,12,false,(93009/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((1239/10000),(263431/500000)), ((7727/62500),(555747/1000000)), ((264991/500000),(200281/250000)), ((53059/125000),(39951/62500)), ((15827/31250),(197343/250000)), ((132783/250000),(430153/500000)), ((27079/125000),(141299/250000)), ((13727/100000),(231809/500000)), ((115917/250000),(42611/50000)), ((266617/500000),(220/251)), ((442461/500000),1), ((97337/500000),(498449/1000000)), ((7727/62500),(93009/250000)), ((722381/1000000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(430153/500000)⟩, ⟨11,13,true,(722381/1000000)⟩, ⟨12,7,true,(13727/100000)⟩, ⟨13,11,false,(498449/1000000)⟩, ⟨14,6,false,(141299/250000)⟩, ⟨15,8,false,(42611/50000)⟩, ⟨16,8,true,(115917/250000)⟩, ⟨17,9,true,(266617/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((13727/100000),(263431/500000)), ((7727/62500),(209019/500000)), ((264991/500000),(200281/250000)), ((53059/125000),(39951/62500)), ((15827/31250),(197343/250000)), ((132783/250000),(430153/500000)), ((27079/125000),(554771/1000000)), ((14047/100000),(427707/1000000)), ((9412/15625),(783523/1000000)), ((580827/1000000),(220/251)), ((442461/500000),1), ((97337/500000),(498449/1000000)), ((7727/62500),(93009/250000)), ((722381/1000000),1)]
def cutGroup3 : List Cut := [⟨18,7,true,(14047/100000)⟩, ⟨19,7,false,(427707/1000000)⟩, ⟨20,8,true,(9412/15625)⟩, ⟨21,9,true,(580827/1000000)⟩, ⟨22,8,false,(783523/1000000)⟩, ⟨23,6,false,(554771/1000000)⟩, ⟨24,1,false,(209019/500000)⟩, ⟨25,0,true,(13727/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((14047/100000),(263431/500000)), ((8039/62500),(209019/500000)), ((135727/250000),(197699/250000)), ((426911/1000000),(39951/62500)), ((15827/31250),(197343/250000)), ((590629/1000000),(430153/500000)), ((27079/125000),(554771/1000000)), ((14047/100000),(427707/1000000)), ((9412/15625),(783523/1000000)), ((580827/1000000),(220/251)), ((442461/500000),1), ((97337/500000),(55169/125000)), ((8039/62500),(93009/250000)), ((722381/1000000),1)]
def cutGroup4 : List Cut := [⟨26,2,false,(197699/250000)⟩, ⟨26,11,false,(55169/125000)⟩, ⟨27,12,true,(8039/62500)⟩, ⟨28,1,true,(8039/62500)⟩, ⟨29,0,true,(14047/100000)⟩, ⟨30,3,true,(426911/1000000)⟩, ⟨31,2,true,(135727/250000)⟩, ⟨31,5,true,(590629/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((52943/200000),(474233/1000000)), ((156147/1000000),(209019/500000)), ((135727/250000),(197699/250000)), ((426911/1000000),(39951/62500)), ((553577/1000000),(197343/250000)), ((162697/250000),(430153/500000)), ((27079/125000),(275763/500000)), ((14047/100000),(427707/1000000)), ((9412/15625),(783523/1000000)), ((580827/1000000),(220/251)), ((442461/500000),1), ((12663/62500),(55169/125000)), ((156147/1000000),(93009/250000)), ((722381/1000000),1)]
def cutGroup5 : List Cut := [⟨32,6,false,(275763/500000)⟩, ⟨33,0,true,(52943/200000)⟩, ⟨34,1,true,(156147/1000000)⟩, ⟨0,11,true,(12663/62500)⟩, ⟨1,0,false,(474233/1000000)⟩, ⟨1,5,true,(162697/250000)⟩, ⟨35,12,true,(156147/1000000)⟩, ⟨3,4,true,(553577/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((52943/200000),(474233/1000000)), ((156147/1000000),(209019/500000)), ((135727/250000),(17293/25000)), ((426911/1000000),(24173/40000)), ((553577/1000000),(91843/125000)), ((162697/250000),(839267/1000000)), ((27079/125000),(275763/500000)), ((14047/100000),(427707/1000000)), ((9412/15625),(783523/1000000)), ((580827/1000000),(220/251)), ((456773/500000),1), ((12663/62500),(108939/250000)), ((156147/1000000),(167633/500000)), ((722381/1000000),1)]
def cutGroup6 : List Cut := [⟨4,2,false,(157399/200000)⟩, ⟨4,11,false,(108939/250000)⟩, ⟨5,2,false,(17293/25000)⟩, ⟨5,10,true,(456773/500000)⟩, ⟨8,4,false,(91843/125000)⟩, ⟨10,3,false,(24173/40000)⟩, ⟨10,12,false,(167633/500000)⟩, ⟨11,5,false,(839267/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((52943/200000),(474233/1000000)), ((156147/1000000),(209019/500000)), ((135727/250000),(17293/25000)), ((426911/1000000),(24173/40000)), ((553577/1000000),(91843/125000)), ((162697/250000),(839267/1000000)), ((249147/1000000),(13681/31250)), ((27819/125000),(23223/62500)), ((9412/15625),(783523/1000000)), ((580827/1000000),(811031/1000000)), ((456773/500000),1), ((12663/62500),(26851/62500)), ((156147/1000000),(167633/500000)), ((106447/125000),1)]
def cutGroup7 : List Cut := [⟨11,13,true,(106447/125000)⟩, ⟨12,7,true,(34729/200000)⟩, ⟨14,6,false,(13681/31250)⟩, ⟨15,11,false,(26851/62500)⟩, ⟨36,9,false,(811031/1000000)⟩, ⟨18,7,true,(27819/125000)⟩, ⟨19,7,false,(23223/62500)⟩, ⟨37,6,true,(249147/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((52943/200000),(462211/1000000)), ((156147/1000000),(192219/500000)), ((553577/1000000),(17293/25000)), ((88167/200000),(24173/40000)), ((553577/1000000),(17293/25000)), ((162697/250000),(839267/1000000)), ((249147/1000000),(13681/31250)), ((27819/125000),(23223/62500)), ((80263/125000),(92037/125000)), ((32303/50000),(811031/1000000)), ((456773/500000),1), ((12663/62500),(26851/62500)), ((156147/1000000),(167633/500000)), ((106447/125000),1)]
def cutGroup8 : List Cut := [⟨20,8,true,(80263/125000)⟩, ⟨21,9,true,(32303/50000)⟩, ⟨22,8,false,(92037/125000)⟩, ⟨38,2,true,(553577/1000000)⟩, ⟨38,4,false,(17293/25000)⟩, ⟨24,1,false,(192219/500000)⟩, ⟨24,3,true,(88167/200000)⟩, ⟨39,0,false,(462211/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((151339/500000),(462211/1000000)), ((82793/500000),(192219/500000)), ((596393/1000000),(17293/25000)), ((445821/1000000),(24173/40000)), ((553577/1000000),(17293/25000)), ((356237/500000),(165271/200000)), ((249147/1000000),(13681/31250)), ((27819/125000),(23223/62500)), ((80263/125000),(92037/125000)), ((32303/50000),(811031/1000000)), ((456773/500000),1), ((12663/62500),(396003/1000000)), ((82793/500000),(167633/500000)), ((106447/125000),1)]
def cutGroup9 : List Cut := [⟨26,11,false,(396003/1000000)⟩, ⟨40,5,false,(165271/200000)⟩, ⟨27,12,true,(82793/500000)⟩, ⟨28,1,true,(82793/500000)⟩, ⟨30,3,true,(445821/1000000)⟩, ⟨31,2,true,(596393/1000000)⟩, ⟨31,5,true,(356237/500000)⟩, ⟨33,0,true,(151339/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((151339/500000),(76997/200000)), ((17759/100000),(354093/1000000)), ((596393/1000000),(17293/25000)), ((445821/1000000),(24173/40000)), ((28751/50000),(17293/25000)), ((46503/62500),(165271/200000)), ((249147/1000000),(13681/31250)), ((27819/125000),(23223/62500)), ((80263/125000),(92037/125000)), ((32303/50000),(811031/1000000)), ((456773/500000),1), ((275439/1000000),(396003/1000000)), ((17759/100000),(29429/100000)), ((106447/125000),1)]
def cutGroup10 : List Cut := [⟨34,1,true,(17759/100000)⟩, ⟨0,11,true,(275439/1000000)⟩, ⟨1,0,false,(76997/200000)⟩, ⟨1,5,true,(46503/62500)⟩, ⟨35,12,true,(17759/100000)⟩, ⟨2,1,false,(354093/1000000)⟩, ⟨3,4,true,(28751/50000)⟩, ⟨3,12,false,(29429/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨4,3,true,(505861/1000000)⟩, ⟨4,10,true,(934239/1000000)⟩, ⟨4,11,false,(373903/1000000)⟩, ⟨5,2,false,(665267/1000000)⟩, ⟨5,10,true,(478439/500000)⟩, ⟨9,4,true,(143883/250000)⟩, ⟨9,12,false,(269977/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_false p hbox hs hstate67


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmpmpp
