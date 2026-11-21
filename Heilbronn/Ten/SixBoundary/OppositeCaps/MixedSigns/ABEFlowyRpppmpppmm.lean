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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRpppmpppm

/-! The scalar contradiction of the AB/EF route Rpppmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpppmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-89265023899/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-24307227191/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8395283603/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-83265787681/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((13683792189/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((991288487/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2175546819/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3276486173/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-156212047817/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-14894170407/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((5231329787/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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

def seeds : List Endpoint := [⟨589, false, (302757898179/500000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨489, false, (74328395229/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨356, false, (1579/2500)⟩, ⟨135, false, (856913/1000000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨245, false, (546946479/800000000)⟩, ⟨239, false, (14491/20000)⟩, ⟨123, false, (6315569057/10000000000)⟩, ⟨235, false, (14491/20000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55828625853/125000000000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (184963590997/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (196527868697/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (313348243557/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (989383201/3125000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (302757898179/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((302757898179/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (92825600599/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((92825600599/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (74328395229/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((74328395229/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (652243783731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((652243783731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (676603719331/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((676603719331/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (154963033281/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((154963033281/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (14491/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((14491/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (1579/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((1579/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (856913/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((856913/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (805586320841/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((805586320841/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (43165514959/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((43165514959/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (830334109927/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((830334109927/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (14491/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((14491/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (101707613923/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((101707613923/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (867637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((867637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (869702837017/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((869702837017/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (546946479/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((546946479/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (14491/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((14491/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (6315569057/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((6315569057/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (14491/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((14491/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (5053537291/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((5053537291/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (15024255629/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((15024255629/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (17533/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((17533/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (4278679209/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((4278679209/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (195996635477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((195996635477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (21965941657/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((21965941657/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (15024255629/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((15024255629/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (856913/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((856913/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (160804035003/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((160804035003/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (20992360213/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((20992360213/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (520928056923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((520928056923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (85515124621/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((85515124621/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13662174481/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13662174481/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (28100083753/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-28100083753/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (55828625853/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-55828625853/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (143087/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-143087/1000000))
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
    floor_seed hs (2,5,1) true (184963590997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-184963590997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (196527868697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-196527868697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (313348243557/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-313348243557/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (989383201/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-989383201/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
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
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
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
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (1,[35, 237]), (-1,[37, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 82, 91, 84, 24], ⟨15, true, (115421/1000000)⟩⟩, ⟨.polynomial 1, [93, 81, 91, 86, 26], ⟨56, true, (170597/1000000)⟩⟩, ⟨.polynomial 2, [101, 66, 99, 73, 17], ⟨29, true, (20809/200000)⟩⟩, ⟨.polynomial 3, [80, 75, 78, 76, 14], ⟨234, true, (108979/1000000)⟩⟩, ⟨.polynomial 4, [78, 65, 75, 73, 16], ⟨246, true, (124889/1000000)⟩⟩, ⟨.polynomial 5, [97, 62, 94, 64, 33], ⟨358, true, (64963/500000)⟩⟩, ⟨.polynomial 6, [97, 0, 95, 62, 33], ⟨138, true, (112641/500000)⟩⟩, ⟨.polynomial 7, [106, 54, 93, 80, 29], ⟨247, true, (64513/500000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (64513/500000)⟩, ⟨138, true, (112641/500000)⟩, ⟨358, true, (64963/500000)⟩, ⟨246, true, (124889/1000000)⟩, ⟨234, true, (108979/1000000)⟩, ⟨29, true, (20809/200000)⟩, ⟨56, true, (170597/1000000)⟩, ⟨15, true, (115421/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 50, 79, 65, 17], ⟨248, true, (5893/50000)⟩⟩, ⟨.polynomial 9, [101, 50, 8, 63, 17], ⟨59, true, (56449/500000)⟩⟩, ⟨.polynomial 10, [102, 50, 8, 65, 17], ⟨57, true, (127307/1000000)⟩⟩, ⟨.polynomial 11, [81, 66, 79, 67, 30], ⟨157, true, (59809/500000)⟩⟩, ⟨.polynomial 12, [109, 57, 94, 85, 34], ⟨129, true, (104361/1000000)⟩⟩, ⟨.polynomial 13, [104, 54, 95, 69, 18], ⟨15, true, (6309/50000)⟩⟩, ⟨.polynomial 13, [105, 55, 96, 70, 35], ⟨139, true, (4067/31250)⟩⟩, ⟨.polynomial 14, [104, 57, 94, 72, 19], ⟨48, true, (142059/1000000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (142059/1000000)⟩, ⟨139, true, (4067/31250)⟩, ⟨15, true, (6309/50000)⟩, ⟨129, true, (104361/1000000)⟩, ⟨157, true, (59809/500000)⟩, ⟨57, true, (127307/1000000)⟩, ⟨59, true, (56449/500000)⟩, ⟨248, true, (5893/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [87, 57, 3, 64, 28], ⟨149, true, (51237/500000)⟩⟩, ⟨.polynomial 16, [90, 106, 63, 117, 8, 108, 45], ⟨128, true, (39249/125000)⟩⟩, ⟨.polynomial 17, [96, 104, 73, 117, 86, 111, 41], ⟨237, true, (118813/1000000)⟩⟩, ⟨.polynomial 18, [11, 101, 62, 116, 79, 106, 33], ⟨17, true, (56757/500000)⟩⟩, ⟨.polynomial 19, [93, 100, 66, 116, 11, 103, 31], ⟨46, true, (122179/1000000)⟩⟩, ⟨.polynomial 20, [4, 117, 8, 0, 92, 104, 36], ⟨69, true, (9983/100000)⟩⟩, ⟨.polynomial 21, [68, 117, 4, 108, 13, 2, 37], ⟨78, true, (69231/500000)⟩⟩, ⟨.polynomial 22, [99, 0, 86, 112, 4, 103, 52], ⟨367, true, (95031/1000000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (95031/1000000)⟩, ⟨78, true, (69231/500000)⟩, ⟨69, true, (9983/100000)⟩, ⟨46, true, (122179/1000000)⟩, ⟨17, true, (56757/500000)⟩, ⟨237, true, (118813/1000000)⟩, ⟨128, true, (39249/125000)⟩, ⟨149, true, (51237/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [87, 103, 84, 104, 85, 1, 53], ⟨679, true, (108803/1000000)⟩⟩, ⟨.polynomial 24, [78, 96, 60, 21, 10, 20, 40], ⟨369, true, (104553/1000000)⟩⟩, ⟨.polynomial 25, [58, 99, 59, 18, 60, 17, 40], ⟨178, true, (100851/1000000)⟩⟩, ⟨.polynomial 26, [117, 94, 107, 105, 116, 96, 58], ⟨368, true, (56891/500000)⟩⟩, ⟨.polynomial 27, [115, 96, 75, 126, 114, 98, 44], ⟨17, true, (7889/62500)⟩⟩, ⟨.polynomial 28, [98, 14, 90, 85, 95, 82, 47], ⟨569, true, (71503/500000)⟩⟩, ⟨.polynomial 29, [125, 13, 90, 117, 27, 77, 45], ⟨79, true, (66751/500000)⟩⟩, ⟨.polynomial 30, [123, 75, 25, 117, 120, 81, 51], ⟨347, true, (15857/125000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (15857/125000)⟩, ⟨79, true, (66751/500000)⟩, ⟨569, true, (71503/500000)⟩, ⟨17, true, (7889/62500)⟩, ⟨368, true, (56891/500000)⟩, ⟨178, true, (100851/1000000)⟩, ⟨369, true, (104553/1000000)⟩, ⟨679, true, (108803/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨347, true, (15857/125000)⟩, ⟨79, true, (66751/500000)⟩, ⟨569, true, (71503/500000)⟩, ⟨17, true, (7889/62500)⟩, ⟨368, true, (56891/500000)⟩, ⟨178, true, (100851/1000000)⟩, ⟨369, true, (104553/1000000)⟩, ⟨679, true, (108803/1000000)⟩, ⟨367, true, (95031/1000000)⟩, ⟨69, true, (9983/100000)⟩, ⟨46, true, (122179/1000000)⟩, ⟨237, true, (118813/1000000)⟩, ⟨149, true, (51237/500000)⟩, ⟨48, true, (142059/1000000)⟩, ⟨139, true, (4067/31250)⟩, ⟨15, true, (6309/50000)⟩, ⟨157, true, (59809/500000)⟩, ⟨57, true, (127307/1000000)⟩, ⟨59, true, (56449/500000)⟩, ⟨248, true, (5893/50000)⟩, ⟨247, true, (64513/500000)⟩, ⟨138, true, (112641/500000)⟩, ⟨358, true, (64963/500000)⟩, ⟨246, true, (124889/1000000)⟩, ⟨234, true, (108979/1000000)⟩, ⟨56, true, (170597/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨489, false, (74328395229/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨135, false, (856913/1000000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨239, false, (14491/20000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55828625853/125000000000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 97, 100, 101, 103, 105, 107, 108, 109, 112, 113, 114, 115, 118, 120, 121, 122, 123, 124, 126, 128, 129, 132] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [71, 87, 15, 8, 94, 58, 48], ⟨167, true, (52633/500000)⟩⟩, ⟨.polynomial 32, [72, 87, 16, 5, 95, 58, 49], ⟨168, true, (84293/500000)⟩⟩, ⟨.polynomial 33, [97, 55, 20, 70, 93, 58, 33], ⟨78, true, (139381/1000000)⟩⟩, ⟨.polynomial 34, [98, 56, 25, 4, 95, 58, 44], ⟨379, true, (33341/250000)⟩⟩, ⟨.polynomial 35, [101, 14, 27], ⟨24, true, (85017/250000)⟩⟩, ⟨.polynomial 36, [53, 22, 75], ⟨37, false, (318303/500000)⟩⟩, ⟨.polynomial 37, [99, 93, 14], ⟨37, true, (281031/1000000)⟩⟩, ⟨.polynomial 38, [100, 93, 11], ⟨38, true, (149891/500000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (149891/500000)⟩, ⟨37, true, (281031/1000000)⟩, ⟨37, false, (318303/500000)⟩, ⟨24, true, (85017/250000)⟩, ⟨379, true, (33341/250000)⟩, ⟨78, true, (139381/1000000)⟩, ⟨168, true, (84293/500000)⟩, ⟨167, true, (52633/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [101, 17, 14], ⟨39, true, (297383/1000000)⟩⟩, ⟨.polynomial 40, [99, 12, 72], ⟨14, true, (9757/31250)⟩⟩, ⟨.polynomial 41, [27, 7, 66], ⟨58, true, (44961/125000)⟩⟩, ⟨.polynomial 42, [22, 90, 81], ⟨235, true, (304813/1000000)⟩⟩, ⟨.polynomial 43, [96, 87, 18], ⟨239, true, (290553/1000000)⟩⟩, ⟨.polynomial 44, [33, 92, 79], ⟨245, true, (157513/500000)⟩⟩, ⟨.polynomial 45, [94, 89, 16], ⟨259, true, (164503/500000)⟩⟩, ⟨.polynomial 46, [93, 92, 14], ⟨127, true, (145633/500000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (145633/500000)⟩, ⟨259, true, (164503/500000)⟩, ⟨245, true, (157513/500000)⟩, ⟨239, true, (290553/1000000)⟩, ⟨235, true, (304813/1000000)⟩, ⟨58, true, (44961/125000)⟩, ⟨14, true, (9757/31250)⟩, ⟨39, true, (297383/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [94, 92, 14], ⟨128, true, (177293/500000)⟩⟩, ⟨.polynomial 48, [94, 92, 24], ⟨279, true, (294803/1000000)⟩⟩, ⟨.polynomial 49, [88, 26, 76], ⟨356, true, (281031/1000000)⟩⟩, ⟨.polynomial 50, [82, 81, 24], ⟨148, true, (286851/1000000)⟩⟩, ⟨.polynomial 51, [36, 76, 25], ⟨158, true, (313469/1000000)⟩⟩, ⟨.polynomial 52, [3, 72], ⟨79, true, (36171/250000)⟩⟩, ⟨.polynomial 53, [14, 16], ⟨378, true, (113229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [74, 100, 110, 120, 15, 106, 0], ⟨368, true, (133527/1000000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (133527/1000000)⟩, ⟨378, true, (113229/1000000)⟩, ⟨79, true, (36171/250000)⟩, ⟨158, true, (313469/1000000)⟩, ⟨148, true, (286851/1000000)⟩, ⟨356, true, (281031/1000000)⟩, ⟨279, true, (294803/1000000)⟩, ⟨128, true, (177293/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 100, 110, 121, 14, 106, 4], ⟨146, true, (363497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 101, 111, 122, 28, 9, 30], ⟨167, true, (13909/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 102, 112, 123, 4, 8, 79], ⟨679, true, (137919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 8, 52, 120, 115, 41, 86], ⟨169, true, (50197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 98, 45, 21, 41, 100, 93], ⟨478, true, (24581/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [76, 98, 118, 122, 42, 101, 9], ⟨468, true, (13059/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 6, 116, 123, 125, 19], ⟨56, true, (35689/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [77, 7, 117, 124, 79, 53], ⟨356, false, (136167/250000)⟩⟩]
def state7 : List Endpoint := [⟨356, false, (136167/250000)⟩, ⟨56, true, (35689/200000)⟩, ⟨468, true, (13059/100000)⟩, ⟨478, true, (24581/250000)⟩, ⟨169, true, (50197/500000)⟩, ⟨679, true, (137919/1000000)⟩, ⟨167, true, (13909/100000)⟩, ⟨146, true, (363497/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 8, 118, 125, 122, 32, 3], ⟨467, true, (19927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 9, 119, 126, 48, 104, 12], ⟨156, true, (46341/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [78, 100, 51, 124, 120, 4, 91], ⟨678, true, (62629/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [78, 98, 38, 125, 30, 117], ⟨247, true, (34281/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [79, 99, 39, 126, 134, 75], ⟨127, false, (626713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [80, 100, 40, 127, 133, 56, 20], ⟨278, true, (170619/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [81, 101, 41, 128, 30, 110, 59], ⟨378, true, (68981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 45, 114, 123, 137, 133, 127], ⟨16, true, (58437/500000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (58437/500000)⟩, ⟨378, true, (68981/500000)⟩, ⟨278, true, (170619/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨247, true, (34281/250000)⟩, ⟨678, true, (62629/500000)⟩, ⟨156, true, (46341/200000)⟩, ⟨467, true, (19927/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (58437/500000)⟩, ⟨378, true, (68981/500000)⟩, ⟨278, true, (170619/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨247, true, (34281/250000)⟩, ⟨678, true, (62629/500000)⟩, ⟨156, true, (46341/200000)⟩, ⟨467, true, (19927/200000)⟩, ⟨356, false, (136167/250000)⟩, ⟨56, true, (35689/200000)⟩, ⟨169, true, (50197/500000)⟩, ⟨679, true, (137919/1000000)⟩, ⟨167, true, (13909/100000)⟩, ⟨146, true, (363497/1000000)⟩, ⟨368, true, (133527/1000000)⟩, ⟨79, true, (36171/250000)⟩, ⟨356, true, (281031/1000000)⟩, ⟨279, true, (294803/1000000)⟩, ⟨127, true, (145633/500000)⟩, ⟨259, true, (164503/500000)⟩, ⟨245, true, (157513/500000)⟩, ⟨239, true, (290553/1000000)⟩, ⟨235, true, (304813/1000000)⟩, ⟨14, true, (9757/31250)⟩, ⟨39, true, (297383/1000000)⟩, ⟨38, true, (149891/500000)⟩, ⟨379, true, (33341/250000)⟩, ⟨168, true, (84293/500000)⟩, ⟨347, true, (15857/125000)⟩, ⟨178, true, (100851/1000000)⟩, ⟨369, true, (104553/1000000)⟩, ⟨367, true, (95031/1000000)⟩, ⟨46, true, (122179/1000000)⟩, ⟨149, true, (51237/500000)⟩, ⟨139, true, (4067/31250)⟩, ⟨59, true, (56449/500000)⟩, ⟨248, true, (5893/50000)⟩, ⟨246, true, (124889/1000000)⟩, ⟨234, true, (108979/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨489, false, (74328395229/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨135, false, (856913/1000000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55828625853/125000000000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 36, 38, 40, 45, 46, 48, 50, 52, 54, 58, 59, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 124, 125, 126, 128, 130, 133, 135, 137, 138, 139] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 13, 85, 37, 19, 73, 69], ⟨569, true, (191639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 73, 19, 5, 20, 74, 70], ⟨579, true, (29559/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 73, 19, 6, 100, 25, 95], ⟨17, true, (167487/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [52, 2, 86, 90, 23, 91], ⟨246, true, (64757/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 16, 88, 89, 42, 85, 32], ⟨346, true, (20217/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [13, 73, 36, 83, 84, 11], ⟨157, true, (67761/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [14, 74, 37, 84, 40, 75, 16], ⟨179, true, (25151/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [51, 5, 33, 85, 87, 81, 77], ⟨478, true, (58437/500000)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (58437/500000)⟩, ⟨179, true, (25151/250000)⟩, ⟨157, true, (67761/500000)⟩, ⟨346, true, (20217/125000)⟩, ⟨246, true, (64757/500000)⟩, ⟨17, true, (167487/1000000)⟩, ⟨579, true, (29559/250000)⟩, ⟨569, true, (191639/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [50, 37, 0, 80, 81, 77, 74], ⟨579, true, (747/6250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [50, 74, 80, 1, 22, 36, 19], ⟨167, true, (9513/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 39, 77, 4, 19, 10, 102], ⟨67, true, (107593/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 76, 2, 78, 107, 36, 35], ⟨37, true, (89693/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [51, 77, 3, 79, 34, 101, 33], ⟨237, true, (155873/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 78, 4, 80, 29, 27, 43], ⟨367, true, (4293/31250)⟩⟩, ⟨.polynomial 54, [110, 72], ⟨58, true, (9967/25000)⟩⟩, ⟨.polynomial 55, [4, 83], ⟨35, true, (707443/1000000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (707443/1000000)⟩, ⟨58, true, (9967/25000)⟩, ⟨367, true, (4293/31250)⟩, ⟨237, true, (155873/1000000)⟩, ⟨37, true, (89693/250000)⟩, ⟨67, true, (107593/1000000)⟩, ⟨167, true, (9513/62500)⟩, ⟨579, true, (747/6250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [100, 23], ⟨124, true, (139897/200000)⟩⟩, ⟨.polynomial 57, [101, 24], ⟨249, true, (139897/200000)⟩⟩, ⟨.polynomial 58, [115, 50, 14], ⟨24, true, (344693/1000000)⟩⟩, ⟨.polynomial 59, [114, 51, 14], ⟨34, true, (75383/200000)⟩⟩, ⟨.polynomial 60, [115, 20, 97], ⟨13, true, (151437/500000)⟩⟩, ⟨.polynomial 61, [116, 113, 35], ⟨38, true, (319527/1000000)⟩⟩, ⟨.polynomial 62, [116, 19, 94], ⟨14, true, (353487/1000000)⟩⟩, ⟨.polynomial 63, [117, 38, 94], ⟨49, true, (82671/250000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (82671/250000)⟩, ⟨14, true, (353487/1000000)⟩, ⟨38, true, (319527/1000000)⟩, ⟨13, true, (151437/500000)⟩, ⟨34, true, (75383/200000)⟩, ⟨24, true, (344693/1000000)⟩, ⟨249, true, (139897/200000)⟩, ⟨124, true, (139897/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨49, true, (82671/250000)⟩, ⟨14, true, (353487/1000000)⟩, ⟨38, true, (319527/1000000)⟩, ⟨13, true, (151437/500000)⟩, ⟨34, true, (75383/200000)⟩, ⟨24, true, (344693/1000000)⟩, ⟨249, true, (139897/200000)⟩, ⟨124, true, (139897/200000)⟩, ⟨35, true, (707443/1000000)⟩, ⟨58, true, (9967/25000)⟩, ⟨367, true, (4293/31250)⟩, ⟨237, true, (155873/1000000)⟩, ⟨37, true, (89693/250000)⟩, ⟨67, true, (107593/1000000)⟩, ⟨167, true, (9513/62500)⟩, ⟨579, true, (747/6250)⟩, ⟨478, true, (58437/500000)⟩, ⟨179, true, (25151/250000)⟩, ⟨17, true, (167487/1000000)⟩, ⟨569, true, (191639/1000000)⟩, ⟨16, true, (58437/500000)⟩, ⟨378, true, (68981/500000)⟩, ⟨278, true, (170619/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨247, true, (34281/250000)⟩, ⟨678, true, (62629/500000)⟩, ⟨356, false, (136167/250000)⟩, ⟨169, true, (50197/500000)⟩, ⟨679, true, (137919/1000000)⟩, ⟨239, true, (290553/1000000)⟩, ⟨379, true, (33341/250000)⟩, ⟨178, true, (100851/1000000)⟩, ⟨149, true, (51237/500000)⟩, ⟨59, true, (56449/500000)⟩, ⟨248, true, (5893/50000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨135, false, (856913/1000000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 45, 50, 53, 57, 59, 60, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [11, 76, 69], ⟨235, true, (341873/1000000)⟩⟩, ⟨.polynomial 65, [25, 77, 67], ⟨245, true, (80781/250000)⟩⟩, ⟨.polynomial 66, [78, 24, 61], ⟨258, true, (356619/1000000)⟩⟩, ⟨.polynomial 67, [80, 76, 22], ⟨259, true, (377639/1000000)⟩⟩, ⟨.polynomial 68, [79, 78, 18], ⟨127, true, (10569/31250)⟩⟩, ⟨.polynomial 69, [79, 78, 33], ⟨279, true, (323919/1000000)⟩⟩, ⟨.polynomial 70, [75, 16, 66], ⟨356, true, (20211/62500)⟩⟩, ⟨.polynomial 71, [76, 37, 22], ⟨359, true, (86471/250000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (86471/250000)⟩, ⟨356, true, (20211/62500)⟩, ⟨279, true, (323919/1000000)⟩, ⟨127, true, (10569/31250)⟩, ⟨259, true, (377639/1000000)⟩, ⟨258, true, (356619/1000000)⟩, ⟨245, true, (80781/250000)⟩, ⟨235, true, (341873/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [71, 24, 39], ⟨148, true, (12429/40000)⟩⟩, ⟨.polynomial 73, [25, 71, 67], ⟨489, true, (151437/500000)⟩⟩, ⟨.polynomial 74, [70, 69, 35], ⟨568, true, (155629/500000)⟩⟩, ⟨.polynomial 0, [19, 93, 14, 44, 61], ⟨15, true, (25507/200000)⟩⟩, ⟨.polynomial 1, [20, 93, 96, 21, 63], ⟨56, true, (7493/40000)⟩⟩, ⟨.polynomial 3, [93, 47, 91, 20, 54], ⟨234, true, (58973/500000)⟩⟩, ⟨.polynomial 4, [12, 87, 20, 91, 56], ⟨246, true, (131257/1000000)⟩⟩, ⟨.polynomial 5, [23, 86, 17, 87, 69], ⟨358, true, (138693/1000000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (138693/1000000)⟩, ⟨246, true, (131257/1000000)⟩, ⟨234, true, (58973/500000)⟩, ⟨56, true, (7493/40000)⟩, ⟨15, true, (25507/200000)⟩, ⟨568, true, (155629/500000)⟩, ⟨489, true, (151437/500000)⟩, ⟨148, true, (12429/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [19, 0, 18, 86, 69], ⟨138, true, (12929/50000)⟩⟩, ⟨.polynomial 7, [22, 80, 100, 24, 65], ⟨247, true, (27693/200000)⟩⟩, ⟨.polynomial 75, [22, 8, 18, 89, 57], ⟨48, true, (179883/1000000)⟩⟩, ⟨.polynomial 8, [5, 9, 25, 90, 58], ⟨248, true, (25019/200000)⟩⟩, ⟨.polynomial 9, [28, 81, 8, 12, 58], ⟨59, true, (2004/15625)⟩⟩, ⟨.polynomial 10, [29, 81, 8, 90, 47], ⟨57, true, (76389/500000)⟩⟩, ⟨.polynomial 12, [108, 54, 104, 29, 70], ⟨129, true, (21269/200000)⟩⟩, ⟨.polynomial 13, [26, 84, 105, 93, 59], ⟨15, true, (64881/500000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (64881/500000)⟩, ⟨129, true, (21269/200000)⟩, ⟨57, true, (76389/500000)⟩, ⟨59, true, (2004/15625)⟩, ⟨248, true, (25019/200000)⟩, ⟨48, true, (179883/1000000)⟩, ⟨247, true, (27693/200000)⟩, ⟨138, true, (12929/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [27, 85, 106, 94, 71], ⟨139, true, (133839/1000000)⟩⟩, ⟨.polynomial 15, [31, 86, 2, 89, 67], ⟨149, true, (12929/125000)⟩⟩, ⟨.polynomial 76, [103, 28, 15, 113, 23, 110, 79], ⟨268, true, (53581/500000)⟩⟩, ⟨.polynomial 19, [34, 108, 18, 112, 7, 47, 68], ⟨46, true, (65377/500000)⟩⟩, ⟨.polynomial 20, [2, 113, 5, 0, 34, 48, 73], ⟨69, true, (15131/125000)⟩⟩, ⟨.polynomial 77, [20, 41, 12, 112, 100, 47, 69], ⟨78, true, (43757/250000)⟩⟩, ⟨.polynomial 24, [98, 36, 57, 16, 5, 15, 75], ⟨369, true, (27153/250000)⟩⟩, ⟨.polynomial 26, [115, 28, 112, 30, 33, 108, 88], ⟨368, true, (13839/100000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (13839/100000)⟩, ⟨369, true, (27153/250000)⟩, ⟨78, true, (43757/250000)⟩, ⟨69, true, (15131/125000)⟩, ⟨46, true, (65377/500000)⟩, ⟨268, true, (53581/500000)⟩, ⟨149, true, (12929/125000)⟩, ⟨139, true, (133839/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [40, 48, 16, 115, 34, 98, 78], ⟨347, true, (1937/12500)⟩⟩, ⟨.polynomial 32, [103, 114, 9, 1, 36, 22, 86], ⟨168, true, (191963/1000000)⟩⟩, ⟨.polynomial 78, [20, 92, 40, 55, 63, 50, 73], ⟨278, true, (4389/25000)⟩⟩, ⟨.polynomial 79, [42, 93, 9, 0, 12, 51, 79], ⟨178, true, (110229/1000000)⟩⟩, ⟨.polynomial 80, [41, 53, 37, 30, 122, 98, 81], ⟨79, true, (181473/1000000)⟩⟩, ⟨.polynomial 34, [45, 95, 21, 0, 39, 52, 83], ⟨379, true, (9983/62500)⟩⟩, ⟨.polynomial 35, [123, 10, 23], ⟨24, true, (355011/1000000)⟩⟩, ⟨.polynomial 81, [124, 120, 12], ⟨28, true, (146581/500000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (146581/500000)⟩, ⟨24, true, (355011/1000000)⟩, ⟨379, true, (9983/62500)⟩, ⟨79, true, (181473/1000000)⟩, ⟨178, true, (110229/1000000)⟩, ⟨278, true, (4389/25000)⟩, ⟨168, true, (191963/1000000)⟩, ⟨347, true, (1937/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨28, true, (146581/500000)⟩, ⟨24, true, (355011/1000000)⟩, ⟨379, true, (9983/62500)⟩, ⟨79, true, (181473/1000000)⟩, ⟨178, true, (110229/1000000)⟩, ⟨168, true, (191963/1000000)⟩, ⟨347, true, (1937/12500)⟩, ⟨368, true, (13839/100000)⟩, ⟨369, true, (27153/250000)⟩, ⟨78, true, (43757/250000)⟩, ⟨69, true, (15131/125000)⟩, ⟨46, true, (65377/500000)⟩, ⟨268, true, (53581/500000)⟩, ⟨149, true, (12929/125000)⟩, ⟨139, true, (133839/1000000)⟩, ⟨57, true, (76389/500000)⟩, ⟨59, true, (2004/15625)⟩, ⟨248, true, (25019/200000)⟩, ⟨48, true, (179883/1000000)⟩, ⟨247, true, (27693/200000)⟩, ⟨138, true, (12929/50000)⟩, ⟨358, true, (138693/1000000)⟩, ⟨246, true, (131257/1000000)⟩, ⟨56, true, (7493/40000)⟩, ⟨568, true, (155629/500000)⟩, ⟨489, true, (151437/500000)⟩, ⟨356, true, (20211/62500)⟩, ⟨279, true, (323919/1000000)⟩, ⟨127, true, (10569/31250)⟩, ⟨259, true, (377639/1000000)⟩, ⟨14, true, (353487/1000000)⟩, ⟨249, true, (139897/200000)⟩, ⟨124, true, (139897/200000)⟩, ⟨35, true, (707443/1000000)⟩, ⟨367, true, (4293/31250)⟩, ⟨67, true, (107593/1000000)⟩, ⟨478, true, (58437/500000)⟩, ⟨17, true, (167487/1000000)⟩, ⟨16, true, (58437/500000)⟩, ⟨378, true, (68981/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 34, 35, 36, 41, 46, 47, 48, 50, 53, 56, 58, 60, 61, 63, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [87, 84, 7], ⟨38, true, (32439/100000)⟩⟩, ⟨.polynomial 39, [88, 11, 9], ⟨39, true, (16133/50000)⟩⟩, ⟨.polynomial 82, [88, 5, 67], ⟨49, true, (367473/1000000)⟩⟩, ⟨.polynomial 41, [18, 12, 65], ⟨58, true, (210403/500000)⟩⟩, ⟨.polynomial 43, [86, 80, 12], ⟨239, true, (73653/250000)⟩⟩, ⟨.polynomial 44, [24, 84, 74], ⟨245, true, (64893/200000)⟩⟩, ⟨.polynomial 47, [84, 18, 11], ⟨128, true, (3137/8000)⟩⟩, ⟨.polynomial 50, [73, 43, 11], ⟨148, true, (320103/1000000)⟩⟩]
def state17 : List Endpoint := [⟨148, true, (320103/1000000)⟩, ⟨128, true, (3137/8000)⟩, ⟨245, true, (64893/200000)⟩, ⟨239, true, (73653/250000)⟩, ⟨58, true, (210403/500000)⟩, ⟨49, true, (367473/1000000)⟩, ⟨39, true, (16133/50000)⟩, ⟨38, true, (32439/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [68, 85, 43, 96, 7, 89, 47], ⟨368, true, (2224/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 21, 93, 97, 39, 41, 1], ⟨146, true, (394149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [69, 22, 94, 98, 7, 41, 35], ⟨469, true, (193173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [70, 23, 95, 99, 48, 39, 15], ⟨167, true, (2029/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [71, 24, 96, 100, 15, 39, 73], ⟨679, true, (75993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 39, 36, 100, 98, 27, 77], ⟨169, true, (101927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 85, 52, 101, 32, 88, 6], ⟨468, true, (141589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 6, 99, 102, 48, 11], ⟨56, true, (5971/31250)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (5971/31250)⟩, ⟨468, true, (141589/1000000)⟩, ⟨169, true, (101927/1000000)⟩, ⟨679, true, (75993/500000)⟩, ⟨167, true, (2029/12500)⟩, ⟨469, true, (193173/500000)⟩, ⟨146, true, (394149/1000000)⟩, ⟨368, true, (2224/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [71, 7, 100, 103, 73, 37], ⟨356, false, (33949/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 8, 101, 104, 103, 23, 53], ⟨467, true, (6721/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [71, 87, 33, 104, 102, 3, 42], ⟨678, true, (133493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [71, 85, 56, 105, 20, 51], ⟨247, true, (139833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [72, 86, 57, 106, 20, 37, 13], ⟨278, true, (182791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [73, 87, 58, 107, 20, 95, 41], ⟨378, true, (145641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 12, 100, 44, 51, 89, 86], ⟨569, true, (110999/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 89, 51, 3, 52, 90, 87], ⟨579, true, (123437/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (123437/1000000)⟩, ⟨569, true, (110999/500000)⟩, ⟨378, true, (145641/1000000)⟩, ⟨278, true, (182791/1000000)⟩, ⟨247, true, (139833/1000000)⟩, ⟨678, true, (133493/1000000)⟩, ⟨467, true, (6721/62500)⟩, ⟨356, false, (33949/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [72, 13, 100, 46, 113, 54, 109], ⟨16, true, (3023/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 90, 52, 5, 114, 55, 110], ⟨17, true, (23781/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [72, 3, 102, 106, 20, 57], ⟨246, true, (131429/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [73, 4, 103, 107, 76, 97, 40], ⟨146, false, (615629/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [68, 16, 105, 106, 45, 20, 64], ⟨468, true, (149161/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 92, 63, 101, 62, 13], ⟨57, true, (153837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [13, 93, 64, 102, 44, 94, 16], ⟨179, true, (1269/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [73, 7, 33, 103, 105, 99, 56], ⟨478, true, (59969/500000)⟩⟩]
def state20 : List Endpoint := [⟨478, true, (59969/500000)⟩, ⟨179, true, (1269/12500)⟩, ⟨57, true, (153837/1000000)⟩, ⟨468, true, (149161/1000000)⟩, ⟨146, false, (615629/1000000)⟩, ⟨246, true, (131429/1000000)⟩, ⟨17, true, (23781/125000)⟩, ⟨16, true, (3023/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨478, true, (59969/500000)⟩, ⟨179, true, (1269/12500)⟩, ⟨57, true, (153837/1000000)⟩, ⟨468, true, (149161/1000000)⟩, ⟨146, false, (615629/1000000)⟩, ⟨246, true, (131429/1000000)⟩, ⟨17, true, (23781/125000)⟩, ⟨16, true, (3023/25000)⟩, ⟨579, true, (123437/1000000)⟩, ⟨569, true, (110999/500000)⟩, ⟨378, true, (145641/1000000)⟩, ⟨278, true, (182791/1000000)⟩, ⟨678, true, (133493/1000000)⟩, ⟨467, true, (6721/62500)⟩, ⟨356, false, (33949/62500)⟩, ⟨56, true, (5971/31250)⟩, ⟨169, true, (101927/1000000)⟩, ⟨679, true, (75993/500000)⟩, ⟨167, true, (2029/12500)⟩, ⟨368, true, (2224/15625)⟩, ⟨239, true, (73653/250000)⟩, ⟨39, true, (16133/50000)⟩, ⟨38, true, (32439/100000)⟩, ⟨178, true, (110229/1000000)⟩, ⟨369, true, (27153/250000)⟩, ⟨78, true, (43757/250000)⟩, ⟨69, true, (15131/125000)⟩, ⟨46, true, (65377/500000)⟩, ⟨149, true, (12929/125000)⟩, ⟨59, true, (2004/15625)⟩, ⟨248, true, (25019/200000)⟩, ⟨356, true, (20211/62500)⟩, ⟨124, true, (139897/200000)⟩, ⟨35, true, (707443/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 23, 27, 30, 31, 36, 40, 41, 42, 43, 45, 48, 49, 58, 64, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 18, 13, 59, 32, 5], ⟨247, true, (71019/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [36, 55, 9, 56, 34, 23, 22], ⟨37, true, (38211/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [37, 56, 10, 57, 17, 79, 28], ⟨67, true, (11237/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 57, 11, 58, 34, 22, 27], ⟨367, true, (148471/1000000)⟩⟩, ⟨.polynomial 55, [1, 60], ⟨35, true, (35611/50000)⟩⟩, ⟨.polynomial 56, [75, 18], ⟨124, true, (353693/500000)⟩⟩, ⟨.polynomial 57, [76, 19], ⟨249, true, (353693/500000)⟩⟩, ⟨.polynomial 58, [88, 34, 12], ⟨24, true, (355183/1000000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (355183/1000000)⟩, ⟨249, true, (353693/500000)⟩, ⟨124, true, (353693/500000)⟩, ⟨35, true, (35611/50000)⟩, ⟨367, true, (148471/1000000)⟩, ⟨67, true, (11237/100000)⟩, ⟨37, true, (38211/100000)⟩, ⟨247, true, (71019/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [88, 15, 72], ⟨13, true, (7673/25000)⟩⟩, ⟨.polynomial 61, [89, 86, 28], ⟨38, true, (20521/62500)⟩⟩, ⟨.polynomial 62, [89, 16, 69], ⟨14, true, (47031/125000)⟩⟩, ⟨.polynomial 83, [13, 36, 66], ⟨58, true, (84373/200000)⟩⟩, ⟨.polynomial 65, [11, 84, 74], ⟨245, true, (164019/500000)⟩⟩, ⟨.polynomial 66, [85, 24, 68], ⟨258, true, (368791/1000000)⟩⟩, ⟨.polynomial 67, [87, 83, 23], ⟨259, true, (203999/500000)⟩⟩, ⟨.polynomial 68, [86, 85, 33], ⟨127, true, (2177/6250)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (2177/6250)⟩, ⟨259, true, (203999/500000)⟩, ⟨258, true, (368791/1000000)⟩, ⟨245, true, (164019/500000)⟩, ⟨58, true, (84373/200000)⟩, ⟨14, true, (47031/125000)⟩, ⟨38, true, (20521/62500)⟩, ⟨13, true, (7673/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [86, 85, 33], ⟨279, true, (168993/500000)⟩⟩, ⟨.polynomial 70, [82, 13, 73], ⟨356, true, (334471/1000000)⟩⟩, ⟨.polynomial 72, [77, 18, 41], ⟨148, true, (323167/1000000)⟩⟩, ⟨.polynomial 73, [19, 77, 73], ⟨489, true, (152969/500000)⟩⟩, ⟨.polynomial 74, [76, 75, 32], ⟨568, true, (319493/1000000)⟩⟩, ⟨.polynomial 0, [16, 99, 12, 50, 69], ⟨15, true, (134697/1000000)⟩⟩, ⟨.polynomial 1, [17, 99, 102, 10, 71], ⟨56, true, (9603/50000)⟩⟩, ⟨.polynomial 3, [99, 53, 97, 17, 62], ⟨234, true, (60631/500000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (60631/500000)⟩, ⟨56, true, (9603/50000)⟩, ⟨15, true, (134697/1000000)⟩, ⟨568, true, (319493/1000000)⟩, ⟨489, true, (152969/500000)⟩, ⟨148, true, (323167/1000000)⟩, ⟨356, true, (334471/1000000)⟩, ⟨279, true, (168993/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 4, [11, 93, 17, 97, 64], ⟨246, true, (66451/500000)⟩⟩, ⟨.polynomial 5, [20, 92, 15, 93, 76], ⟨358, true, (140813/1000000)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 92, 76], ⟨138, true, (66443/250000)⟩⟩, ⟨.polynomial 84, [107, 1, 17, 9, 77], ⟨368, true, (71719/500000)⟩⟩, ⟨.polynomial 8, [4, 8, 21, 95, 65], ⟨248, true, (25543/200000)⟩⟩, ⟨.polynomial 85, [23, 42, 4, 88, 33], ⟨247, true, (3591/25000)⟩⟩, ⟨.polynomial 10, [25, 86, 7, 95, 44], ⟨57, true, (19353/125000)⟩⟩, ⟨.polynomial 12, [113, 59, 109, 25, 77], ⟨129, true, (336/3125)⟩⟩]
def state24 : List Endpoint := [⟨129, true, (336/3125)⟩, ⟨57, true, (19353/125000)⟩, ⟨247, true, (3591/25000)⟩, ⟨248, true, (25543/200000)⟩, ⟨368, true, (71719/500000)⟩, ⟨138, true, (66443/250000)⟩, ⟨358, true, (140813/1000000)⟩, ⟨246, true, (66451/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [23, 89, 110, 98, 77], ⟨139, true, (26893/200000)⟩⟩, ⟨.polynomial 15, [26, 90, 1, 93, 73], ⟨149, true, (104597/1000000)⟩⟩, ⟨.polynomial 76, [107, 24, 13, 117, 20, 114, 84], ⟨268, true, (27583/250000)⟩⟩, ⟨.polynomial 19, [29, 112, 16, 116, 6, 42, 74], ⟨46, true, (16753/125000)⟩⟩, ⟨.polynomial 20, [2, 117, 4, 0, 29, 43, 79], ⟨69, true, (63053/500000)⟩⟩, ⟨.polynomial 77, [18, 35, 10, 116, 104, 43, 75], ⟨78, true, (192161/1000000)⟩⟩, ⟨.polynomial 24, [102, 31, 54, 14, 5, 13, 81], ⟨369, true, (55201/500000)⟩⟩, ⟨.polynomial 30, [34, 39, 13, 118, 29, 101, 83], ⟨347, true, (159607/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (159607/1000000)⟩, ⟨369, true, (55201/500000)⟩, ⟨78, true, (192161/1000000)⟩, ⟨69, true, (63053/500000)⟩, ⟨46, true, (16753/125000)⟩, ⟨268, true, (27583/250000)⟩, ⟨149, true, (104597/1000000)⟩, ⟨139, true, (26893/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, true, (159607/1000000)⟩, ⟨369, true, (55201/500000)⟩, ⟨78, true, (192161/1000000)⟩, ⟨69, true, (63053/500000)⟩, ⟨46, true, (16753/125000)⟩, ⟨268, true, (27583/250000)⟩, ⟨149, true, (104597/1000000)⟩, ⟨139, true, (26893/200000)⟩, ⟨129, true, (336/3125)⟩, ⟨57, true, (19353/125000)⟩, ⟨247, true, (3591/25000)⟩, ⟨248, true, (25543/200000)⟩, ⟨368, true, (71719/500000)⟩, ⟨138, true, (66443/250000)⟩, ⟨358, true, (140813/1000000)⟩, ⟨246, true, (66451/500000)⟩, ⟨234, true, (60631/500000)⟩, ⟨56, true, (9603/50000)⟩, ⟨15, true, (134697/1000000)⟩, ⟨568, true, (319493/1000000)⟩, ⟨489, true, (152969/500000)⟩, ⟨356, true, (334471/1000000)⟩, ⟨279, true, (168993/500000)⟩, ⟨127, true, (2177/6250)⟩, ⟨259, true, (203999/500000)⟩, ⟨14, true, (47031/125000)⟩, ⟨38, true, (20521/62500)⟩, ⟨13, true, (7673/25000)⟩, ⟨24, true, (355183/1000000)⟩, ⟨249, true, (353693/500000)⟩, ⟨124, true, (353693/500000)⟩, ⟨35, true, (35611/50000)⟩, ⟨367, true, (148471/1000000)⟩, ⟨67, true, (11237/100000)⟩, ⟨478, true, (59969/500000)⟩, ⟨179, true, (1269/12500)⟩, ⟨468, true, (149161/1000000)⟩, ⟨17, true, (23781/125000)⟩, ⟨579, true, (123437/1000000)⟩, ⟨378, true, (145641/1000000)⟩, ⟨239, true, (73653/250000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 43, 46, 48, 50, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [72, 83, 18, 12, 27, 19, 56], ⟨168, true, (49493/250000)⟩⟩, ⟨.polynomial 78, [17, 61, 30, 40, 41, 35, 45], ⟨278, true, (185749/1000000)⟩⟩, ⟨.polynomial 79, [32, 62, 8, 0, 10, 36, 51], ⟨178, true, (56539/500000)⟩⟩, ⟨.polynomial 80, [31, 38, 28, 25, 91, 67, 53], ⟨79, true, (197623/1000000)⟩⟩, ⟨.polynomial 34, [35, 64, 18, 0, 30, 42, 55], ⟨379, true, (166459/1000000)⟩⟩, ⟨.polynomial 81, [92, 88, 10], ⟨28, true, (74083/250000)⟩⟩, ⟨.polynomial 38, [92, 89, 18], ⟨38, true, (164719/500000)⟩⟩, ⟨.polynomial 39, [93, 10, 8], ⟨39, true, (82377/250000)⟩⟩]
def state26 : List Endpoint := [⟨39, true, (82377/250000)⟩, ⟨38, true, (164719/500000)⟩, ⟨28, true, (74083/250000)⟩, ⟨379, true, (166459/1000000)⟩, ⟨79, true, (197623/1000000)⟩, ⟨178, true, (56539/500000)⟩, ⟨278, true, (185749/1000000)⟩, ⟨168, true, (49493/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 82, [93, 4, 72], ⟨49, true, (383623/1000000)⟩⟩, ⟨.polynomial 41, [18, 11, 70], ⟨58, true, (87997/200000)⟩⟩, ⟨.polynomial 43, [91, 85, 11], ⟨239, true, (148201/500000)⟩⟩, ⟨.polynomial 44, [21, 89, 79], ⟨245, true, (8241/25000)⟩⟩, ⟨.polynomial 47, [89, 17, 11], ⟨128, true, (50163/125000)⟩⟩, ⟨.polynomial 50, [78, 47, 10], ⟨148, true, (5094/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [73, 90, 47, 101, 7, 94, 53], ⟨368, true, (4519/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 20, 98, 102, 40, 45, 1], ⟨146, true, (404157/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (404157/1000000)⟩, ⟨368, true, (4519/31250)⟩, ⟨148, true, (5094/15625)⟩, ⟨128, true, (50163/125000)⟩, ⟨245, true, (8241/25000)⟩, ⟨239, true, (148201/500000)⟩, ⟨58, true, (87997/200000)⟩, ⟨49, true, (383623/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [74, 21, 99, 103, 7, 45, 36], ⟨469, true, (393409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 22, 100, 104, 54, 40, 14], ⟨167, true, (42747/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 23, 101, 105, 14, 40, 78], ⟨679, true, (19801/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 40, 36, 105, 103, 26, 82], ⟨169, true, (102293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [75, 5, 103, 106, 51, 10], ⟨56, true, (195129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 6, 104, 107, 77, 35], ⟨356, false, (21713/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 7, 105, 108, 107, 22, 56], ⟨467, true, (54421/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [77, 91, 32, 108, 106, 59, 42], ⟨678, true, (136469/1000000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (136469/1000000)⟩, ⟨467, true, (54421/500000)⟩, ⟨356, false, (21713/40000)⟩, ⟨56, true, (195129/1000000)⟩, ⟨169, true, (102293/1000000)⟩, ⟨679, true, (19801/125000)⟩, ⟨167, true, (42747/250000)⟩, ⟨469, true, (393409/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [77, 89, 61, 109, 18, 35, 11], ⟨278, true, (93177/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [78, 90, 62, 110, 18, 98, 38], ⟨378, true, (2301/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 10, 103, 41, 50, 92, 89], ⟨569, true, (239381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 92, 50, 37, 51, 93, 90], ⟨579, true, (126683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [77, 11, 103, 43, 116, 53, 112], ⟨16, true, (771/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [78, 93, 51, 39, 117, 54, 113], ⟨17, true, (101669/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [77, 3, 105, 109, 18, 59], ⟨246, true, (33277/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [78, 4, 106, 110, 81, 100, 37], ⟨146, false, (615479/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (615479/1000000)⟩, ⟨246, true, (33277/250000)⟩, ⟨17, true, (101669/500000)⟩, ⟨16, true, (771/6250)⟩, ⟨579, true, (126683/1000000)⟩, ⟨569, true, (239381/1000000)⟩, ⟨378, true, (2301/15625)⟩, ⟨278, true, (93177/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨146, false, (615479/1000000)⟩, ⟨246, true, (33277/250000)⟩, ⟨17, true, (101669/500000)⟩, ⟨16, true, (771/6250)⟩, ⟨579, true, (126683/1000000)⟩, ⟨569, true, (239381/1000000)⟩, ⟨378, true, (2301/15625)⟩, ⟨278, true, (93177/500000)⟩, ⟨678, true, (136469/1000000)⟩, ⟨467, true, (54421/500000)⟩, ⟨356, false, (21713/40000)⟩, ⟨56, true, (195129/1000000)⟩, ⟨169, true, (102293/1000000)⟩, ⟨679, true, (19801/125000)⟩, ⟨167, true, (42747/250000)⟩, ⟨368, true, (4519/31250)⟩, ⟨148, true, (5094/15625)⟩, ⟨239, true, (148201/500000)⟩, ⟨39, true, (82377/250000)⟩, ⟨38, true, (164719/500000)⟩, ⟨379, true, (166459/1000000)⟩, ⟨178, true, (56539/500000)⟩, ⟨369, true, (55201/500000)⟩, ⟨78, true, (192161/1000000)⟩, ⟨69, true, (63053/500000)⟩, ⟨46, true, (16753/125000)⟩, ⟨149, true, (104597/1000000)⟩, ⟨139, true, (26893/200000)⟩, ⟨248, true, (25543/200000)⟩, ⟨489, true, (152969/500000)⟩, ⟨356, true, (334471/1000000)⟩, ⟨124, true, (353693/500000)⟩, ⟨35, true, (35611/50000)⟩, ⟨367, true, (148471/1000000)⟩, ⟨478, true, (59969/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 24, 25, 27, 29, 33, 34, 35, 36, 38, 39, 43, 52, 53, 62, 63, 64, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [35, 14, 69, 70, 28, 16, 34], ⟨468, true, (477/3125)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 56, 34, 65, 33, 12], ⟨57, true, (38863/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 57, 35, 66, 29, 58, 14], ⟨179, true, (1589/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [40, 7, 23, 67, 69, 63, 32], ⟨478, true, (120331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 18, 13, 62, 35, 5], ⟨247, true, (145207/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 58, 9, 59, 37, 24, 23], ⟨37, true, (388239/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [42, 59, 10, 60, 17, 82, 30], ⟨67, true, (11377/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 60, 11, 61, 37, 22, 29], ⟨367, true, (37993/250000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (37993/250000)⟩, ⟨67, true, (11377/100000)⟩, ⟨37, true, (388239/1000000)⟩, ⟨247, true, (145207/1000000)⟩, ⟨478, true, (120331/1000000)⟩, ⟨179, true, (1589/15625)⟩, ⟨57, true, (38863/250000)⟩, ⟨468, true, (477/3125)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [1, 63], ⟨35, true, (35681/50000)⟩⟩, ⟨.polynomial 56, [78, 18], ⟨124, true, (177173/250000)⟩⟩, ⟨.polynomial 57, [79, 19], ⟨249, true, (177173/250000)⟩⟩, ⟨.polynomial 58, [91, 36, 12], ⟨24, true, (90033/250000)⟩⟩, ⟨.polynomial 86, [92, 5, 81], ⟨27, true, (29977/100000)⟩⟩, ⟨.polynomial 87, [63, 7, 77], ⟨57, false, (187837/500000)⟩⟩, ⟨.polynomial 60, [93, 17, 77], ⟨13, true, (3867/12500)⟩⟩, ⟨.polynomial 61, [94, 91, 30], ⟨38, true, (20663/62500)⟩⟩]
def state31 : List Endpoint := [⟨38, true, (20663/62500)⟩, ⟨13, true, (3867/12500)⟩, ⟨57, false, (187837/500000)⟩, ⟨27, true, (29977/100000)⟩, ⟨24, true, (90033/250000)⟩, ⟨249, true, (177173/250000)⟩, ⟨124, true, (177173/250000)⟩, ⟨35, true, (35681/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [94, 18, 74], ⟨14, true, (194669/500000)⟩⟩, ⟨.polynomial 83, [15, 40, 71], ⟨58, true, (440613/1000000)⟩⟩, ⟨.polynomial 65, [13, 89, 79], ⟨245, true, (331207/1000000)⟩⟩, ⟨.polynomial 66, [90, 26, 73], ⟨258, true, (186177/500000)⟩⟩, ⟨.polynomial 67, [92, 88, 25], ⟨259, true, (425381/1000000)⟩⟩, ⟨.polynomial 68, [91, 90, 35], ⟨127, true, (89247/250000)⟩⟩, ⟨.polynomial 69, [91, 90, 35], ⟨279, true, (43051/125000)⟩⟩, ⟨.polynomial 70, [87, 15, 78], ⟨356, true, (84493/250000)⟩⟩]
def state32 : List Endpoint := [⟨356, true, (84493/250000)⟩, ⟨279, true, (43051/125000)⟩, ⟨127, true, (89247/250000)⟩, ⟨259, true, (425381/1000000)⟩, ⟨258, true, (186177/500000)⟩, ⟨245, true, (331207/1000000)⟩, ⟨58, true, (440613/1000000)⟩, ⟨14, true, (194669/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 72, [82, 20, 45], ⟨148, true, (326409/1000000)⟩⟩, ⟨.polynomial 73, [21, 82, 78], ⟨489, true, (306331/1000000)⟩⟩, ⟨.polynomial 74, [81, 80, 34], ⟨568, true, (322469/1000000)⟩⟩, ⟨.polynomial 1, [18, 103, 106, 9, 76], ⟨56, true, (12217/62500)⟩⟩, ⟨.polynomial 3, [103, 56, 101, 18, 68], ⟨234, true, (122289/1000000)⟩⟩, ⟨.polynomial 4, [10, 97, 18, 101, 70], ⟨246, true, (33369/250000)⟩⟩, ⟨.polynomial 5, [21, 96, 14, 97, 81], ⟨358, true, (141379/1000000)⟩⟩, ⟨.polynomial 6, [16, 0, 15, 96, 81], ⟨138, true, (267867/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (267867/1000000)⟩, ⟨358, true, (141379/1000000)⟩, ⟨246, true, (33369/250000)⟩, ⟨234, true, (122289/1000000)⟩, ⟨56, true, (12217/62500)⟩, ⟨568, true, (322469/1000000)⟩, ⟨489, true, (306331/1000000)⟩, ⟨148, true, (326409/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 84, [111, 1, 16, 8, 82], ⟨368, true, (145737/1000000)⟩⟩, ⟨.polynomial 8, [4, 7, 22, 99, 71], ⟨248, true, (25663/200000)⟩⟩, ⟨.polynomial 85, [24, 43, 4, 92, 34], ⟨247, true, (72747/500000)⟩⟩, ⟨.polynomial 88, [0, 61, 24, 93, 79], ⟨479, true, (583/6250)⟩⟩, ⟨.polynomial 10, [27, 91, 8, 100, 46], ⟨57, true, (155751/1000000)⟩⟩, ⟨.polynomial 12, [118, 63, 114, 27, 84], ⟨129, true, (107847/1000000)⟩⟩, ⟨.polynomial 13, [23, 94, 115, 103, 84], ⟨139, true, (134843/1000000)⟩⟩, ⟨.polynomial 89, [26, 103, 33, 110, 25], ⟨237, true, (2129/12500)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (2129/12500)⟩, ⟨139, true, (134843/1000000)⟩, ⟨129, true, (107847/1000000)⟩, ⟨57, true, (155751/1000000)⟩, ⟨479, true, (583/6250)⟩, ⟨247, true, (72747/500000)⟩, ⟨248, true, (25663/200000)⟩, ⟨368, true, (145737/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨237, true, (2129/12500)⟩, ⟨139, true, (134843/1000000)⟩, ⟨129, true, (107847/1000000)⟩, ⟨57, true, (155751/1000000)⟩, ⟨479, true, (583/6250)⟩, ⟨247, true, (72747/500000)⟩, ⟨248, true, (25663/200000)⟩, ⟨368, true, (145737/1000000)⟩, ⟨138, true, (267867/1000000)⟩, ⟨358, true, (141379/1000000)⟩, ⟨246, true, (33369/250000)⟩, ⟨234, true, (122289/1000000)⟩, ⟨56, true, (12217/62500)⟩, ⟨568, true, (322469/1000000)⟩, ⟨148, true, (326409/1000000)⟩, ⟨356, true, (84493/250000)⟩, ⟨279, true, (43051/125000)⟩, ⟨127, true, (89247/250000)⟩, ⟨259, true, (425381/1000000)⟩, ⟨258, true, (186177/500000)⟩, ⟨14, true, (194669/500000)⟩, ⟨38, true, (20663/62500)⟩, ⟨24, true, (90033/250000)⟩, ⟨249, true, (177173/250000)⟩, ⟨124, true, (177173/250000)⟩, ⟨35, true, (35681/50000)⟩, ⟨367, true, (37993/250000)⟩, ⟨37, true, (388239/1000000)⟩, ⟨478, true, (120331/1000000)⟩, ⟨179, true, (1589/15625)⟩, ⟨468, true, (477/3125)⟩, ⟨17, true, (101669/500000)⟩, ⟨16, true, (771/6250)⟩, ⟨579, true, (126683/1000000)⟩, ⟨378, true, (2301/15625)⟩, ⟨169, true, (102293/1000000)⟩, ⟨239, true, (148201/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 30, 31, 32, 34, 36, 37, 39, 42, 43, 44, 46, 52, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 15, [23, 58, 2, 60, 43], ⟨149, true, (104807/1000000)⟩⟩, ⟨.polynomial 76, [74, 22, 14, 84, 20, 81, 53], ⟨268, true, (111289/1000000)⟩⟩, ⟨.polynomial 19, [26, 79, 16, 83, 8, 34, 44], ⟨46, true, (134997/1000000)⟩⟩, ⟨.polynomial 20, [2, 84, 5, 0, 26, 35, 49], ⟨69, true, (128469/1000000)⟩⟩, ⟨.polynomial 77, [18, 31, 12, 83, 71, 35, 45], ⟨78, true, (197549/1000000)⟩⟩, ⟨.polynomial 24, [69, 28, 40, 16, 6, 15, 51], ⟨369, true, (5543/50000)⟩⟩, ⟨.polynomial 30, [31, 34, 15, 85, 27, 68, 53], ⟨347, true, (20061/125000)⟩⟩, ⟨.polynomial 78, [18, 62, 30, 41, 43, 35, 47], ⟨278, true, (93971/500000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (93971/500000)⟩, ⟨347, true, (20061/125000)⟩, ⟨369, true, (5543/50000)⟩, ⟨78, true, (197549/1000000)⟩, ⟨69, true, (128469/1000000)⟩, ⟨46, true, (134997/1000000)⟩, ⟨268, true, (111289/1000000)⟩, ⟨149, true, (104807/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 79, [32, 63, 7, 0, 10, 36, 53], ⟨178, true, (56811/500000)⟩⟩, ⟨.polynomial 80, [31, 38, 29, 25, 91, 13, 55], ⟨79, true, (103133/500000)⟩⟩, ⟨.polynomial 34, [35, 65, 19, 0, 31, 43, 57], ⟨379, true, (169943/1000000)⟩⟩, ⟨.polynomial 38, [91, 88, 18], ⟨38, true, (331737/1000000)⟩⟩, ⟨.polynomial 39, [92, 8, 6], ⟨39, true, (332329/1000000)⟩⟩, ⟨.polynomial 82, [92, 3, 17], ⟨49, true, (196273/500000)⟩⟩, ⟨.polynomial 41, [17, 9, 70], ⟨58, true, (4463/10000)⟩⟩, ⟨.polynomial 42, [15, 87, 80], ⟨235, true, (2227/6250)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (2227/6250)⟩, ⟨58, true, (4463/10000)⟩, ⟨49, true, (196273/500000)⟩, ⟨39, true, (332329/1000000)⟩, ⟨38, true, (331737/1000000)⟩, ⟨379, true, (169943/1000000)⟩, ⟨79, true, (103133/500000)⟩, ⟨178, true, (56811/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [91, 85, 10], ⟨239, true, (14843/50000)⟩⟩, ⟨.polynomial 44, [22, 89, 79], ⟨245, true, (165747/500000)⟩⟩, ⟨.polynomial 90, [90, 10, 74], ⟨258, true, (186971/500000)⟩⟩, ⟨.polynomial 50, [78, 47, 10], ⟨148, true, (326953/1000000)⟩⟩, ⟨.polynomial 91, [48, 24, 75], ⟨489, true, (306611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 19, 98, 102, 41, 45, 1], ⟨146, true, (407829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [76, 20, 99, 103, 8, 45, 1], ⟨469, true, (79217/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 21, 100, 104, 54, 40, 14], ⟨167, true, (175773/1000000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (175773/1000000)⟩, ⟨469, true, (79217/200000)⟩, ⟨146, true, (407829/1000000)⟩, ⟨489, true, (306611/1000000)⟩, ⟨148, true, (326953/1000000)⟩, ⟨258, true, (186971/500000)⟩, ⟨245, true, (165747/500000)⟩, ⟨239, true, (14843/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [78, 22, 101, 105, 14, 40, 79], ⟨679, true, (16157/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [77, 40, 37, 105, 13, 34], ⟨368, true, (73091/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 41, 38, 106, 104, 27, 84], ⟨169, true, (6409/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [79, 92, 30, 54, 110, 11], ⟨237, true, (17153/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 2, 105, 108, 53, 13], ⟨56, true, (49109/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 3, 106, 109, 81, 38], ⟨356, false, (542729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [81, 4, 107, 110, 109, 23, 58], ⟨467, true, (109057/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [81, 93, 34, 110, 108, 61, 44], ⟨678, true, (137741/1000000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (137741/1000000)⟩, ⟨467, true, (109057/1000000)⟩, ⟨356, false, (542729/1000000)⟩, ⟨56, true, (49109/250000)⟩, ⟨237, true, (17153/100000)⟩, ⟨169, true, (6409/62500)⟩, ⟨368, true, (73091/500000)⟩, ⟨679, true, (16157/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [81, 91, 63, 111, 20, 99, 40], ⟨378, true, (73923/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [79, 11, 104, 43, 51, 93, 91], ⟨569, true, (248863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [80, 93, 51, 39, 57, 33], ⟨479, true, (18663/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 94, 52, 40, 53, 95, 93], ⟨579, true, (64271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 13, 105, 46, 118, 56, 114], ⟨16, true, (124763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [82, 2, 53, 42, 119, 57, 115], ⟨17, true, (210631/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [81, 4, 107, 111, 20, 61], ⟨246, true, (133513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [82, 5, 108, 112, 85, 102, 38], ⟨146, false, (153863/250000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (153863/250000)⟩, ⟨246, true, (133513/1000000)⟩, ⟨17, true, (210631/1000000)⟩, ⟨16, true, (124763/1000000)⟩, ⟨579, true, (64271/500000)⟩, ⟨479, true, (18663/200000)⟩, ⟨569, true, (248863/1000000)⟩, ⟨378, true, (73923/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨146, false, (153863/250000)⟩, ⟨246, true, (133513/1000000)⟩, ⟨17, true, (210631/1000000)⟩, ⟨16, true, (124763/1000000)⟩, ⟨579, true, (64271/500000)⟩, ⟨479, true, (18663/200000)⟩, ⟨569, true, (248863/1000000)⟩, ⟨378, true, (73923/500000)⟩, ⟨678, true, (137741/1000000)⟩, ⟨467, true, (109057/1000000)⟩, ⟨356, false, (542729/1000000)⟩, ⟨56, true, (49109/250000)⟩, ⟨237, true, (17153/100000)⟩, ⟨169, true, (6409/62500)⟩, ⟨368, true, (73091/500000)⟩, ⟨679, true, (16157/100000)⟩, ⟨167, true, (175773/1000000)⟩, ⟨489, true, (306611/1000000)⟩, ⟨148, true, (326953/1000000)⟩, ⟨258, true, (186971/500000)⟩, ⟨239, true, (14843/50000)⟩, ⟨39, true, (332329/1000000)⟩, ⟨38, true, (331737/1000000)⟩, ⟨379, true, (169943/1000000)⟩, ⟨178, true, (56811/500000)⟩, ⟨369, true, (5543/50000)⟩, ⟨78, true, (197549/1000000)⟩, ⟨69, true, (128469/1000000)⟩, ⟨46, true, (134997/1000000)⟩, ⟨149, true, (104807/1000000)⟩, ⟨139, true, (134843/1000000)⟩, ⟨248, true, (25663/200000)⟩, ⟨356, true, (84493/250000)⟩, ⟨124, true, (177173/250000)⟩, ⟨35, true, (35681/50000)⟩, ⟨367, true, (37993/250000)⟩, ⟨478, true, (120331/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 27, 28, 29, 31, 34, 35, 36, 37, 39, 41, 46, 55, 64, 65, 66, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [37, 16, 70, 71, 31, 18, 36], ⟨468, true, (153231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 58, 36, 66, 35, 12], ⟨57, true, (155943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 59, 37, 67, 32, 60, 15], ⟨179, true, (20361/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [42, 7, 26, 68, 70, 64, 20], ⟨478, true, (60209/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 13, 63, 37, 5], ⟨247, true, (145753/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [43, 60, 9, 61, 39, 27, 26], ⟨37, true, (4881/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [44, 61, 10, 62, 17, 83, 33], ⟨67, true, (57167/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [45, 62, 11, 63, 39, 21, 32], ⟨367, true, (3831/25000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (3831/25000)⟩, ⟨67, true, (57167/500000)⟩, ⟨37, true, (4881/12500)⟩, ⟨247, true, (145753/1000000)⟩, ⟨478, true, (60209/500000)⟩, ⟨179, true, (20361/200000)⟩, ⟨57, true, (155943/1000000)⟩, ⟨468, true, (153231/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [1, 65], ⟨35, true, (89273/125000)⟩⟩, ⟨.polynomial 56, [79, 18], ⟨124, true, (708907/1000000)⟩⟩, ⟨.polynomial 57, [80, 19], ⟨249, true, (708907/1000000)⟩⟩, ⟨.polynomial 58, [92, 39, 12], ⟨24, true, (36151/100000)⟩⟩, ⟨.polynomial 60, [92, 15, 76], ⟨13, true, (310763/1000000)⟩⟩, ⟨.polynomial 61, [93, 90, 27], ⟨38, true, (166091/500000)⟩⟩, ⟨.polynomial 62, [93, 16, 73], ⟨14, true, (396631/1000000)⟩⟩, ⟨.polynomial 83, [13, 41, 71], ⟨58, true, (111623/250000)⟩⟩]
def state41 : List Endpoint := [⟨58, true, (111623/250000)⟩, ⟨14, true, (396631/1000000)⟩, ⟨38, true, (166091/500000)⟩, ⟨13, true, (310763/1000000)⟩, ⟨24, true, (36151/100000)⟩, ⟨249, true, (708907/1000000)⟩, ⟨124, true, (708907/1000000)⟩, ⟨35, true, (89273/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [28, 88, 81], ⟨235, true, (35753/100000)⟩⟩, ⟨.polynomial 65, [12, 89, 79], ⟨245, true, (331753/1000000)⟩⟩, ⟨.polynomial 67, [91, 87, 24], ⟨259, true, (434863/1000000)⟩⟩, ⟨.polynomial 68, [90, 89, 35], ⟨127, true, (361773/1000000)⟩⟩, ⟨.polynomial 69, [90, 89, 35], ⟨279, true, (34757/100000)⟩⟩, ⟨.polynomial 70, [86, 13, 78], ⟨356, true, (8481/25000)⟩⟩, ⟨.polynomial 72, [81, 18, 46], ⟨148, true, (1022/3125)⟩⟩, ⟨.polynomial 73, [19, 28, 78], ⟨489, true, (306733/1000000)⟩⟩]
def state42 : List Endpoint := [⟨489, true, (306733/1000000)⟩, ⟨148, true, (1022/3125)⟩, ⟨356, true, (8481/25000)⟩, ⟨279, true, (34757/100000)⟩, ⟨127, true, (361773/1000000)⟩, ⟨259, true, (434863/1000000)⟩, ⟨245, true, (331753/1000000)⟩, ⟨235, true, (35753/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [81, 80, 32], ⟨568, true, (323741/1000000)⟩⟩, ⟨.polynomial 1, [16, 102, 105, 9, 76], ⟨56, true, (49141/250000)⟩⟩, ⟨.polynomial 3, [102, 57, 100, 16, 68], ⟨234, true, (61257/500000)⟩⟩, ⟨.polynomial 4, [9, 96, 16, 100, 70], ⟨246, true, (66787/500000)⟩⟩, ⟨.polynomial 92, [111, 93, 22, 11, 80], ⟨237, true, (173013/1000000)⟩⟩, ⟨.polynomial 5, [20, 96, 15, 97, 82], ⟨358, true, (5669/40000)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 96, 82], ⟨138, true, (33657/125000)⟩⟩, ⟨.polynomial 84, [111, 1, 17, 9, 83], ⟨368, true, (146887/1000000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (146887/1000000)⟩, ⟨138, true, (33657/125000)⟩, ⟨358, true, (5669/40000)⟩, ⟨237, true, (173013/1000000)⟩, ⟨246, true, (66787/500000)⟩, ⟨234, true, (61257/500000)⟩, ⟨56, true, (49141/250000)⟩, ⟨568, true, (323741/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨368, true, (146887/1000000)⟩, ⟨138, true, (33657/125000)⟩, ⟨358, true, (5669/40000)⟩, ⟨237, true, (173013/1000000)⟩, ⟨246, true, (66787/500000)⟩, ⟨234, true, (61257/500000)⟩, ⟨56, true, (49141/250000)⟩, ⟨568, true, (323741/1000000)⟩, ⟨489, true, (306733/1000000)⟩, ⟨148, true, (1022/3125)⟩, ⟨356, true, (8481/25000)⟩, ⟨279, true, (34757/100000)⟩, ⟨127, true, (361773/1000000)⟩, ⟨259, true, (434863/1000000)⟩, ⟨14, true, (396631/1000000)⟩, ⟨38, true, (166091/500000)⟩, ⟨13, true, (310763/1000000)⟩, ⟨24, true, (36151/100000)⟩, ⟨249, true, (708907/1000000)⟩, ⟨124, true, (708907/1000000)⟩, ⟨35, true, (89273/125000)⟩, ⟨367, true, (3831/25000)⟩, ⟨37, true, (4881/12500)⟩, ⟨478, true, (60209/500000)⟩, ⟨179, true, (20361/200000)⟩, ⟨468, true, (153231/1000000)⟩, ⟨146, false, (153863/250000)⟩, ⟨17, true, (210631/1000000)⟩, ⟨16, true, (124763/1000000)⟩, ⟨579, true, (64271/500000)⟩, ⟨378, true, (73923/500000)⟩, ⟨467, true, (109057/1000000)⟩, ⟨356, false, (542729/1000000)⟩, ⟨169, true, (6409/62500)⟩, ⟨258, true, (186971/500000)⟩, ⟨239, true, (14843/50000)⟩, ⟨149, true, (104807/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 34, 35, 36, 39, 41, 42, 45, 51, 52, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 8, [5, 8, 18, 67, 40], ⟨248, true, (128487/1000000)⟩⟩, ⟨.polynomial 85, [20, 32, 5, 60, 27], ⟨247, true, (145801/1000000)⟩⟩, ⟨.polynomial 88, [0, 38, 20, 61, 48], ⟨479, true, (747/8000)⟩⟩, ⟨.polynomial 10, [23, 60, 9, 68, 35], ⟨57, true, (78031/500000)⟩⟩, ⟨.polynomial 12, [86, 40, 82, 23, 53], ⟨129, true, (1686/15625)⟩⟩, ⟨.polynomial 13, [21, 63, 83, 71, 53], ⟨139, true, (6753/50000)⟩⟩, ⟨.polynomial 15, [24, 64, 1, 66, 49], ⟨149, true, (52421/500000)⟩⟩, ⟨.polynomial 76, [80, 22, 14, 90, 41, 87, 59], ⟨268, true, (11177/100000)⟩⟩]
def state44 : List Endpoint := [⟨268, true, (11177/100000)⟩, ⟨149, true, (52421/500000)⟩, ⟨139, true, (6753/50000)⟩, ⟨129, true, (1686/15625)⟩, ⟨57, true, (78031/500000)⟩, ⟨479, true, (747/8000)⟩, ⟨247, true, (145801/1000000)⟩, ⟨248, true, (128487/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 19, [27, 85, 17, 89, 7, 36, 50], ⟨46, true, (27067/200000)⟩⟩, ⟨.polynomial 20, [2, 90, 4, 0, 27, 37, 55], ⟨69, true, (64849/500000)⟩⟩, ⟨.polynomial 77, [19, 32, 11, 89, 77, 37, 51], ⟨78, true, (199617/1000000)⟩⟩, ⟨.polynomial 24, [75, 29, 44, 16, 5, 15, 57], ⟨369, true, (55497/500000)⟩⟩, ⟨.polynomial 30, [32, 35, 14, 91, 27, 74, 59], ⟨347, true, (160869/1000000)⟩⟩, ⟨.polynomial 78, [18, 68, 31, 43, 48, 36, 53], ⟨278, true, (9431/50000)⟩⟩, ⟨.polynomial 79, [33, 69, 7, 0, 9, 37, 59], ⟨178, true, (56877/500000)⟩⟩, ⟨.polynomial 80, [32, 39, 29, 26, 97, 12, 61], ⟨79, true, (52703/250000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (52703/250000)⟩, ⟨178, true, (56877/500000)⟩, ⟨278, true, (9431/50000)⟩, ⟨347, true, (160869/1000000)⟩, ⟨369, true, (55497/500000)⟩, ⟨78, true, (199617/1000000)⟩, ⟨69, true, (64849/500000)⟩, ⟨46, true, (27067/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 34, [36, 71, 18, 0, 31, 45, 63], ⟨379, true, (2686/15625)⟩⟩, ⟨.polynomial 38, [97, 94, 17], ⟨38, true, (332887/1000000)⟩⟩, ⟨.polynomial 39, [98, 8, 6], ⟨39, true, (83423/250000)⟩⟩, ⟨.polynomial 82, [98, 3, 16], ⟨49, true, (397187/1000000)⟩⟩, ⟨.polynomial 41, [16, 9, 76], ⟨58, true, (448679/1000000)⟩⟩, ⟨.polynomial 42, [24, 93, 86], ⟨235, true, (359013/1000000)⟩⟩, ⟨.polynomial 43, [97, 91, 10], ⟨239, true, (148497/500000)⟩⟩, ⟨.polynomial 44, [21, 95, 85], ⟨245, true, (331801/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (331801/1000000)⟩, ⟨239, true, (148497/500000)⟩, ⟨235, true, (359013/1000000)⟩, ⟨58, true, (448679/1000000)⟩, ⟨49, true, (397187/1000000)⟩, ⟨39, true, (83423/250000)⟩, ⟨38, true, (332887/1000000)⟩, ⟨379, true, (2686/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 90, [96, 10, 80], ⟨258, true, (18731/50000)⟩⟩, ⟨.polynomial 50, [84, 48, 10], ⟨148, true, (81793/250000)⟩⟩, ⟨.polynomial 91, [49, 23, 81], ⟨489, true, (306793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 19, 104, 108, 41, 46, 1], ⟨146, true, (409611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [82, 20, 105, 109, 8, 46, 1], ⟨469, true, (198651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 21, 106, 110, 56, 41, 14], ⟨167, true, (5573/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [84, 22, 107, 111, 14, 41, 85], ⟨679, true, (81601/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [83, 41, 37, 111, 13, 33], ⟨368, true, (73583/500000)⟩⟩]
def state47 : List Endpoint := [⟨368, true, (73583/500000)⟩, ⟨679, true, (81601/500000)⟩, ⟨167, true, (5573/31250)⟩, ⟨469, true, (198651/500000)⟩, ⟨146, true, (409611/1000000)⟩, ⟨489, true, (306793/1000000)⟩, ⟨148, true, (81793/250000)⟩, ⟨258, true, (18731/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 42, 38, 112, 110, 26, 90], ⟨169, true, (102647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [85, 98, 29, 55, 116, 11], ⟨237, true, (173689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [85, 2, 111, 114, 54, 13], ⟨56, true, (98467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [86, 3, 112, 115, 87, 37], ⟨356, false, (54267/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 4, 113, 116, 115, 23, 59], ⟨467, true, (109137/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [87, 99, 33, 116, 114, 62, 44], ⟨678, true, (34519/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [87, 97, 65, 117, 20, 105, 39], ⟨378, true, (148183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [85, 11, 110, 43, 52, 99, 97], ⟨569, true, (254009/1000000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (254009/1000000)⟩, ⟨378, true, (148183/1000000)⟩, ⟨678, true, (34519/250000)⟩, ⟨467, true, (109137/1000000)⟩, ⟨356, false, (54267/100000)⟩, ⟨56, true, (98467/500000)⟩, ⟨237, true, (173689/1000000)⟩, ⟨169, true, (102647/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨569, true, (254009/1000000)⟩, ⟨378, true, (148183/1000000)⟩, ⟨678, true, (34519/250000)⟩, ⟨467, true, (109137/1000000)⟩, ⟨356, false, (54267/100000)⟩, ⟨56, true, (98467/500000)⟩, ⟨237, true, (173689/1000000)⟩, ⟨169, true, (102647/1000000)⟩, ⟨368, true, (73583/500000)⟩, ⟨679, true, (81601/500000)⟩, ⟨167, true, (5573/31250)⟩, ⟨469, true, (198651/500000)⟩, ⟨489, true, (306793/1000000)⟩, ⟨148, true, (81793/250000)⟩, ⟨258, true, (18731/50000)⟩, ⟨245, true, (331801/1000000)⟩, ⟨239, true, (148497/500000)⟩, ⟨39, true, (83423/250000)⟩, ⟨38, true, (332887/1000000)⟩, ⟨379, true, (2686/15625)⟩, ⟨178, true, (56877/500000)⟩, ⟨369, true, (55497/500000)⟩, ⟨78, true, (199617/1000000)⟩, ⟨69, true, (64849/500000)⟩, ⟨46, true, (27067/200000)⟩, ⟨149, true, (52421/500000)⟩, ⟨139, true, (6753/50000)⟩, ⟨247, true, (145801/1000000)⟩, ⟨248, true, (128487/1000000)⟩, ⟨246, true, (66787/500000)⟩, ⟨356, true, (8481/25000)⟩, ⟨279, true, (34757/100000)⟩, ⟨127, true, (361773/1000000)⟩, ⟨259, true, (434863/1000000)⟩, ⟨14, true, (396631/1000000)⟩, ⟨249, true, (708907/1000000)⟩, ⟨124, true, (708907/1000000)⟩, ⟨35, true, (89273/125000)⟩, ⟨367, true, (3831/25000)⟩, ⟨478, true, (60209/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 22, 23, 25, 28, 29, 30, 31, 33, 34, 38, 39, 44, 50, 51, 52, 53, 54, 58, 59, 60, 61, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 62, 32, 27, 35, 25], ⟨479, true, (93381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 63, 33, 28, 34, 64, 62], ⟨579, true, (32389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 13, 74, 31, 87, 36, 83], ⟨16, true, (25109/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 2, 34, 30, 88, 37, 84], ⟨17, true, (26829/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [50, 4, 76, 80, 19, 39], ⟨246, true, (6679/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 5, 77, 81, 54, 71, 30], ⟨146, false, (76931/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [46, 16, 79, 80, 34, 19, 45], ⟨468, true, (30679/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 67, 45, 75, 44, 12], ⟨57, true, (78071/500000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (78071/500000)⟩, ⟨468, true, (30679/200000)⟩, ⟨146, false, (76931/125000)⟩, ⟨246, true, (6679/50000)⟩, ⟨17, true, (26829/125000)⟩, ⟨16, true, (25109/200000)⟩, ⟨579, true, (32389/250000)⟩, ⟨479, true, (93381/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 68, 46, 76, 34, 69, 15], ⟨179, true, (101861/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [51, 7, 28, 77, 79, 73, 21], ⟨478, true, (120441/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 13, 72, 46, 5], ⟨247, true, (29179/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [52, 69, 9, 70, 48, 29, 28], ⟨37, true, (391573/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [53, 70, 10, 71, 17, 92, 35], ⟨67, true, (114599/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 71, 11, 72, 43, 21, 34], ⟨367, true, (153789/1000000)⟩⟩, ⟨.polynomial 55, [1, 74], ⟨35, true, (714449/1000000)⟩⟩, ⟨.polynomial 56, [88, 18], ⟨124, true, (708987/1000000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (708987/1000000)⟩, ⟨35, true, (714449/1000000)⟩, ⟨367, true, (153789/1000000)⟩, ⟨67, true, (114599/1000000)⟩, ⟨37, true, (391573/1000000)⟩, ⟨247, true, (29179/200000)⟩, ⟨478, true, (120441/1000000)⟩, ⟨179, true, (101861/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [89, 19], ⟨249, true, (708987/1000000)⟩⟩, ⟨.polynomial 58, [101, 41, 12], ⟨24, true, (72383/200000)⟩⟩, ⟨.polynomial 60, [101, 15, 85], ⟨13, true, (62309/200000)⟩⟩, ⟨.polynomial 61, [102, 99, 27], ⟨38, true, (166583/500000)⟩⟩, ⟨.polynomial 62, [102, 16, 82], ⟨14, true, (50079/125000)⟩⟩, ⟨.polynomial 83, [13, 43, 80], ⟨58, true, (448759/1000000)⟩⟩, ⟨.polynomial 64, [28, 97, 90], ⟨235, true, (359689/1000000)⟩⟩, ⟨.polynomial 65, [12, 98, 88], ⟨245, true, (66379/200000)⟩⟩]
def state51 : List Endpoint := [⟨245, true, (66379/200000)⟩, ⟨235, true, (359689/1000000)⟩, ⟨58, true, (448759/1000000)⟩, ⟨14, true, (50079/125000)⟩, ⟨38, true, (166583/500000)⟩, ⟨13, true, (62309/200000)⟩, ⟨24, true, (72383/200000)⟩, ⟨249, true, (708987/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 67, [100, 96, 24], ⟨259, true, (440009/1000000)⟩⟩, ⟨.polynomial 68, [99, 98, 35], ⟨127, true, (22771/62500)⟩⟩, ⟨.polynomial 69, [99, 98, 35], ⟨279, true, (174601/500000)⟩⟩, ⟨.polynomial 70, [95, 13, 87], ⟨356, true, (339789/1000000)⟩⟩, ⟨.polynomial 72, [90, 18, 48], ⟨148, true, (65439/200000)⟩⟩, ⟨.polynomial 73, [19, 28, 87], ⟨489, true, (153411/500000)⟩⟩, ⟨.polynomial 74, [90, 89, 32], ⟨568, true, (81019/250000)⟩⟩, ⟨.polynomial 1, [16, 111, 114, 9, 85], ⟨56, true, (3078/15625)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (3078/15625)⟩, ⟨568, true, (81019/250000)⟩, ⟨489, true, (153411/500000)⟩, ⟨148, true, (65439/200000)⟩, ⟨356, true, (339789/1000000)⟩, ⟨279, true, (174601/500000)⟩, ⟨127, true, (22771/62500)⟩, ⟨259, true, (440009/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨56, true, (3078/15625)⟩, ⟨568, true, (81019/250000)⟩, ⟨489, true, (153411/500000)⟩, ⟨148, true, (65439/200000)⟩, ⟨356, true, (339789/1000000)⟩, ⟨279, true, (174601/500000)⟩, ⟨127, true, (22771/62500)⟩, ⟨259, true, (440009/1000000)⟩, ⟨245, true, (66379/200000)⟩, ⟨235, true, (359689/1000000)⟩, ⟨14, true, (50079/125000)⟩, ⟨38, true, (166583/500000)⟩, ⟨13, true, (62309/200000)⟩, ⟨24, true, (72383/200000)⟩, ⟨249, true, (708987/1000000)⟩, ⟨124, true, (708987/1000000)⟩, ⟨35, true, (714449/1000000)⟩, ⟨367, true, (153789/1000000)⟩, ⟨37, true, (391573/1000000)⟩, ⟨478, true, (120441/1000000)⟩, ⟨179, true, (101861/1000000)⟩, ⟨468, true, (30679/200000)⟩, ⟨146, false, (76931/125000)⟩, ⟨17, true, (26829/125000)⟩, ⟨16, true, (25109/200000)⟩, ⟨579, true, (32389/250000)⟩, ⟨378, true, (148183/1000000)⟩, ⟨467, true, (109137/1000000)⟩, ⟨356, false, (54267/100000)⟩, ⟨169, true, (102647/1000000)⟩, ⟨258, true, (18731/50000)⟩, ⟨239, true, (148497/500000)⟩, ⟨149, true, (52421/500000)⟩, ⟨248, true, (128487/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 28, 29, 30, 33, 35, 36, 39, 46, 48, 57, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 3, [73, 33, 71, 15, 39], ⟨234, true, (122581/1000000)⟩⟩, ⟨.polynomial 4, [9, 67, 15, 71, 41], ⟨246, true, (66801/500000)⟩⟩, ⟨.polynomial 92, [82, 64, 20, 11, 51], ⟨237, true, (34891/200000)⟩⟩, ⟨.polynomial 5, [19, 67, 14, 68, 53], ⟨358, true, (141931/1000000)⟩⟩, ⟨.polynomial 6, [16, 0, 15, 67, 53], ⟨138, true, (135053/500000)⟩⟩, ⟨.polynomial 84, [82, 1, 16, 9, 54], ⟨368, true, (18439/125000)⟩⟩, ⟨.polynomial 8, [5, 8, 20, 70, 43], ⟨248, true, (25707/200000)⟩⟩, ⟨.polynomial 85, [22, 34, 5, 63, 29], ⟨247, true, (18239/125000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (18239/125000)⟩, ⟨248, true, (25707/200000)⟩, ⟨368, true, (18439/125000)⟩, ⟨138, true, (135053/500000)⟩, ⟨358, true, (141931/1000000)⟩, ⟨237, true, (34891/200000)⟩, ⟨246, true, (66801/500000)⟩, ⟨234, true, (122581/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 88, [0, 40, 22, 64, 51], ⟨479, true, (93403/1000000)⟩⟩, ⟨.polynomial 10, [25, 63, 9, 71, 37], ⟨57, true, (78099/500000)⟩⟩, ⟨.polynomial 12, [89, 42, 85, 25, 56], ⟨129, true, (107919/1000000)⟩⟩, ⟨.polynomial 13, [23, 66, 86, 74, 56], ⟨139, true, (135181/1000000)⟩⟩, ⟨.polynomial 15, [26, 67, 1, 69, 52], ⟨149, true, (52427/500000)⟩⟩, ⟨.polynomial 76, [83, 24, 14, 93, 43, 90, 62], ⟨268, true, (111987/1000000)⟩⟩, ⟨.polynomial 19, [29, 88, 17, 92, 7, 38, 53], ⟨46, true, (135489/1000000)⟩⟩, ⟨.polynomial 20, [2, 93, 4, 0, 29, 39, 58], ⟨69, true, (130369/1000000)⟩⟩]
def state54 : List Endpoint := [⟨69, true, (130369/1000000)⟩, ⟨46, true, (135489/1000000)⟩, ⟨268, true, (111987/1000000)⟩, ⟨149, true, (52427/500000)⟩, ⟨139, true, (135181/1000000)⟩, ⟨129, true, (107919/1000000)⟩, ⟨57, true, (78099/500000)⟩, ⟨479, true, (93403/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 77, [19, 34, 11, 92, 80, 39, 54], ⟨78, true, (12539/62500)⟩⟩, ⟨.polynomial 93, [78, 24, 46, 26, 5, 87, 58], ⟨369, true, (111119/1000000)⟩⟩, ⟨.polynomial 30, [34, 37, 14, 94, 29, 77, 62], ⟨347, true, (80533/500000)⟩⟩, ⟨.polynomial 78, [18, 71, 33, 45, 50, 38, 56], ⟨278, true, (23621/125000)⟩⟩, ⟨.polynomial 79, [35, 72, 7, 0, 9, 39, 62], ⟨178, true, (28453/250000)⟩⟩, ⟨.polynomial 80, [34, 41, 31, 26, 100, 12, 64], ⟨79, true, (213237/1000000)⟩⟩, ⟨.polynomial 34, [38, 74, 18, 0, 33, 47, 66], ⟨379, true, (43247/250000)⟩⟩, ⟨.polynomial 38, [100, 97, 17], ⟨38, true, (41689/125000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (41689/125000)⟩, ⟨379, true, (43247/250000)⟩, ⟨79, true, (213237/1000000)⟩, ⟨178, true, (28453/250000)⟩, ⟨278, true, (23621/125000)⟩, ⟨347, true, (80533/500000)⟩, ⟨369, true, (111119/1000000)⟩, ⟨78, true, (12539/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 39, [101, 8, 6], ⟨39, true, (41811/125000)⟩⟩, ⟨.polynomial 82, [101, 3, 16], ⟨49, true, (9991/25000)⟩⟩, ⟨.polynomial 41, [16, 9, 79], ⟨58, true, (224911/500000)⟩⟩, ⟨.polynomial 42, [24, 96, 89], ⟨235, true, (72091/200000)⟩⟩, ⟨.polynomial 43, [100, 94, 10], ⟨239, true, (297119/1000000)⟩⟩, ⟨.polynomial 44, [21, 98, 88], ⟨245, true, (41489/125000)⟩⟩, ⟨.polynomial 90, [99, 10, 83], ⟨258, true, (46871/125000)⟩⟩, ⟨.polynomial 50, [87, 50, 10], ⟨148, true, (327253/1000000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (327253/1000000)⟩, ⟨258, true, (46871/125000)⟩, ⟨245, true, (41489/125000)⟩, ⟨239, true, (297119/1000000)⟩, ⟨235, true, (72091/200000)⟩, ⟨58, true, (224911/500000)⟩, ⟨49, true, (9991/25000)⟩, ⟨39, true, (41811/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 91, [51, 23, 84], ⟨489, true, (76711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 19, 107, 111, 43, 48, 1], ⟨146, true, (410557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [85, 20, 108, 112, 8, 48, 1], ⟨469, true, (99477/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 21, 109, 113, 58, 41, 14], ⟨167, true, (4493/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [87, 22, 110, 114, 14, 41, 88], ⟨679, true, (164057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [86, 41, 37, 114, 13, 33], ⟨368, true, (2953/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 42, 38, 115, 113, 26, 93], ⟨169, true, (12837/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [88, 101, 29, 57, 119, 11], ⟨237, true, (34961/200000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (34961/200000)⟩, ⟨169, true, (12837/125000)⟩, ⟨368, true, (2953/20000)⟩, ⟨679, true, (164057/1000000)⟩, ⟨167, true, (4493/25000)⟩, ⟨469, true, (99477/250000)⟩, ⟨146, true, (410557/1000000)⟩, ⟨489, true, (76711/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [88, 2, 114, 117, 56, 13], ⟨56, true, (49293/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 3, 115, 118, 90, 37], ⟨356, false, (108527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [90, 4, 116, 119, 118, 23, 61], ⟨467, true, (54587/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [90, 102, 33, 119, 117, 64, 44], ⟨678, true, (138171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [90, 100, 67, 120, 20, 108, 39], ⟨378, true, (148379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [88, 11, 113, 43, 52, 102, 100], ⟨569, true, (256811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [89, 102, 52, 38, 60, 33], ⟨479, true, (18681/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [90, 103, 53, 39, 54, 104, 102], ⟨579, true, (65053/500000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (65053/500000)⟩, ⟨479, true, (18681/200000)⟩, ⟨569, true, (256811/1000000)⟩, ⟨378, true, (148379/1000000)⟩, ⟨678, true, (138171/1000000)⟩, ⟨467, true, (54587/500000)⟩, ⟨356, false, (108527/200000)⟩, ⟨56, true, (49293/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨579, true, (65053/500000)⟩, ⟨479, true, (18681/200000)⟩, ⟨569, true, (256811/1000000)⟩, ⟨378, true, (148379/1000000)⟩, ⟨678, true, (138171/1000000)⟩, ⟨467, true, (54587/500000)⟩, ⟨356, false, (108527/200000)⟩, ⟨56, true, (49293/250000)⟩, ⟨237, true, (34961/200000)⟩, ⟨169, true, (12837/125000)⟩, ⟨368, true, (2953/20000)⟩, ⟨679, true, (164057/1000000)⟩, ⟨167, true, (4493/25000)⟩, ⟨469, true, (99477/250000)⟩, ⟨489, true, (76711/250000)⟩, ⟨148, true, (327253/1000000)⟩, ⟨258, true, (46871/125000)⟩, ⟨245, true, (41489/125000)⟩, ⟨239, true, (297119/1000000)⟩, ⟨39, true, (41811/125000)⟩, ⟨38, true, (41689/125000)⟩, ⟨379, true, (43247/250000)⟩, ⟨178, true, (28453/250000)⟩, ⟨369, true, (111119/1000000)⟩, ⟨78, true, (12539/62500)⟩, ⟨69, true, (130369/1000000)⟩, ⟨46, true, (135489/1000000)⟩, ⟨149, true, (52427/500000)⟩, ⟨139, true, (135181/1000000)⟩, ⟨247, true, (18239/125000)⟩, ⟨248, true, (25707/200000)⟩, ⟨246, true, (66801/500000)⟩, ⟨356, true, (339789/1000000)⟩, ⟨279, true, (174601/500000)⟩, ⟨14, true, (50079/125000)⟩, ⟨249, true, (708987/1000000)⟩, ⟨124, true, (708987/1000000)⟩, ⟨35, true, (714449/1000000)⟩, ⟨367, true, (153789/1000000)⟩, ⟨478, true, (120441/1000000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 25, 27, 30, 31, 32, 33, 35, 36, 40, 41, 46, 52, 53, 58, 62, 63, 64, 65, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 13, 72, 31, 85, 34, 81], ⟨16, true, (62987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 2, 34, 30, 86, 35, 82], ⟨17, true, (108407/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [48, 4, 74, 78, 19, 37], ⟨246, true, (26721/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [49, 5, 75, 79, 52, 69, 30], ⟨146, false, (307723/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [44, 16, 77, 78, 34, 19, 43], ⟨468, true, (153451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 65, 43, 73, 42, 12], ⟨57, true, (156239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 66, 44, 74, 34, 67, 15], ⟨179, true, (10189/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [49, 7, 28, 75, 77, 71, 21], ⟨478, true, (1882/15625)⟩⟩]
def state59 : List Endpoint := [⟨478, true, (1882/15625)⟩, ⟨179, true, (10189/100000)⟩, ⟨57, true, (156239/1000000)⟩, ⟨468, true, (153451/1000000)⟩, ⟨146, false, (307723/500000)⟩, ⟨246, true, (26721/200000)⟩, ⟨17, true, (108407/500000)⟩, ⟨16, true, (62987/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 13, 70, 44, 5], ⟨247, true, (36489/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 67, 9, 68, 46, 29, 28], ⟨37, true, (392169/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [51, 68, 10, 69, 17, 90, 35], ⟨67, true, (114739/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 69, 11, 70, 43, 21, 34], ⟨367, true, (154089/1000000)⟩⟩, ⟨.polynomial 55, [1, 72], ⟨35, true, (714589/1000000)⟩⟩, ⟨.polynomial 56, [86, 18], ⟨124, true, (22157/31250)⟩⟩, ⟨.polynomial 57, [87, 19], ⟨249, true, (22157/31250)⟩⟩, ⟨.polynomial 58, [99, 41, 12], ⟨24, true, (181047/500000)⟩⟩]
def state60 : List Endpoint := [⟨24, true, (181047/500000)⟩, ⟨249, true, (22157/31250)⟩, ⟨124, true, (22157/31250)⟩, ⟨35, true, (714589/1000000)⟩, ⟨367, true, (154089/1000000)⟩, ⟨67, true, (114739/1000000)⟩, ⟨37, true, (392169/1000000)⟩, ⟨247, true, (36489/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [99, 15, 83], ⟨13, true, (155987/500000)⟩⟩, ⟨.polynomial 61, [100, 97, 27], ⟨38, true, (6673/20000)⟩⟩, ⟨.polynomial 62, [100, 16, 80], ⟨14, true, (201407/500000)⟩⟩, ⟨.polynomial 83, [13, 43, 78], ⟨58, true, (449863/1000000)⟩⟩, ⟨.polynomial 64, [28, 95, 88], ⟨235, true, (72161/200000)⟩⟩, ⟨.polynomial 65, [12, 96, 86], ⟨245, true, (82989/250000)⟩⟩, ⟨.polynomial 67, [98, 94, 24], ⟨259, true, (442811/1000000)⟩⟩, ⟨.polynomial 68, [97, 96, 35], ⟨127, true, (9143/25000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (9143/25000)⟩, ⟨259, true, (442811/1000000)⟩, ⟨245, true, (82989/250000)⟩, ⟨235, true, (72161/200000)⟩, ⟨58, true, (449863/1000000)⟩, ⟨14, true, (201407/500000)⟩, ⟨38, true, (6673/20000)⟩, ⟨13, true, (155987/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 69, [97, 96, 35], ⟨279, true, (350057/1000000)⟩⟩, ⟨.polynomial 70, [93, 13, 85], ⟨356, true, (340089/1000000)⟩⟩, ⟨.polynomial 72, [88, 18, 48], ⟨148, true, (16363/50000)⟩⟩, ⟨.polynomial 73, [19, 28, 85], ⟨489, true, (306853/1000000)⟩⟩, ⟨.polynomial 74, [88, 87, 32], ⟨568, true, (324171/1000000)⟩⟩, ⟨.polynomial 1, [16, 109, 112, 9, 83], ⟨56, true, (197203/1000000)⟩⟩, ⟨.polynomial 3, [109, 60, 107, 16, 75], ⟨234, true, (122601/1000000)⟩⟩, ⟨.polynomial 4, [9, 103, 16, 107, 77], ⟨246, true, (26723/200000)⟩⟩]
def state62 : List Endpoint := [⟨246, true, (26723/200000)⟩, ⟨234, true, (122601/1000000)⟩, ⟨56, true, (197203/1000000)⟩, ⟨568, true, (324171/1000000)⟩, ⟨489, true, (306853/1000000)⟩, ⟨148, true, (16363/50000)⟩, ⟨356, true, (340089/1000000)⟩, ⟨279, true, (350057/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨246, true, (26723/200000)⟩, ⟨234, true, (122601/1000000)⟩, ⟨56, true, (197203/1000000)⟩, ⟨568, true, (324171/1000000)⟩, ⟨489, true, (306853/1000000)⟩, ⟨148, true, (16363/50000)⟩, ⟨356, true, (340089/1000000)⟩, ⟨279, true, (350057/1000000)⟩, ⟨127, true, (9143/25000)⟩, ⟨259, true, (442811/1000000)⟩, ⟨235, true, (72161/200000)⟩, ⟨14, true, (201407/500000)⟩, ⟨38, true, (6673/20000)⟩, ⟨13, true, (155987/500000)⟩, ⟨24, true, (181047/500000)⟩, ⟨249, true, (22157/31250)⟩, ⟨124, true, (22157/31250)⟩, ⟨35, true, (714589/1000000)⟩, ⟨367, true, (154089/1000000)⟩, ⟨37, true, (392169/1000000)⟩, ⟨478, true, (1882/15625)⟩, ⟨179, true, (10189/100000)⟩, ⟨468, true, (153451/1000000)⟩, ⟨146, false, (307723/500000)⟩, ⟨17, true, (108407/500000)⟩, ⟨16, true, (62987/500000)⟩, ⟨579, true, (65053/500000)⟩, ⟨378, true, (148379/1000000)⟩, ⟨467, true, (54587/500000)⟩, ⟨356, false, (108527/200000)⟩, ⟨169, true, (12837/125000)⟩, ⟨258, true, (46871/125000)⟩, ⟨239, true, (297119/1000000)⟩, ⟨149, true, (52427/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 32, 35, 37, 38, 41, 48, 50, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 92, [80, 62, 19, 10, 49], ⟨237, true, (10951/62500)⟩⟩, ⟨.polynomial 5, [18, 65, 13, 66, 51], ⟨358, true, (142033/1000000)⟩⟩, ⟨.polynomial 6, [15, 0, 14, 65, 51], ⟨138, true, (67633/250000)⟩⟩, ⟨.polynomial 84, [80, 1, 15, 9, 52], ⟨368, true, (18479/125000)⟩⟩, ⟨.polynomial 8, [5, 8, 19, 68, 41], ⟨248, true, (128551/1000000)⟩⟩, ⟨.polynomial 85, [21, 33, 5, 61, 28], ⟨247, true, (36491/250000)⟩⟩, ⟨.polynomial 88, [0, 39, 21, 62, 49], ⟨479, true, (18683/200000)⟩⟩, ⟨.polynomial 10, [24, 61, 9, 69, 36], ⟨57, true, (39067/250000)⟩⟩]
def state63 : List Endpoint := [⟨57, true, (39067/250000)⟩, ⟨479, true, (18683/200000)⟩, ⟨247, true, (36491/250000)⟩, ⟨248, true, (128551/1000000)⟩, ⟨368, true, (18479/125000)⟩, ⟨138, true, (67633/250000)⟩, ⟨358, true, (142033/1000000)⟩, ⟨237, true, (10951/62500)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 12, [87, 41, 83, 24, 54], ⟨129, true, (4317/40000)⟩⟩, ⟨.polynomial 13, [22, 64, 84, 72, 54], ⟨139, true, (135247/1000000)⟩⟩, ⟨.polynomial 15, [25, 65, 1, 67, 50], ⟨149, true, (104859/1000000)⟩⟩, ⟨.polynomial 76, [81, 23, 14, 91, 42, 88, 60], ⟨268, true, (112087/1000000)⟩⟩, ⟨.polynomial 19, [28, 86, 17, 90, 7, 37, 51], ⟨46, true, (13557/100000)⟩⟩, ⟨.polynomial 20, [2, 91, 4, 0, 28, 38, 56], ⟨69, true, (8171/62500)⟩⟩, ⟨.polynomial 77, [19, 33, 11, 90, 78, 38, 52], ⟨78, true, (201161/1000000)⟩⟩, ⟨.polynomial 93, [76, 24, 45, 25, 5, 85, 56], ⟨369, true, (111609/1000000)⟩⟩]
def state64 : List Endpoint := [⟨369, true, (111609/1000000)⟩, ⟨78, true, (201161/1000000)⟩, ⟨69, true, (8171/62500)⟩, ⟨46, true, (13557/100000)⟩, ⟨268, true, (112087/1000000)⟩, ⟨149, true, (104859/1000000)⟩, ⟨139, true, (135247/1000000)⟩, ⟨129, true, (4317/40000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [33, 36, 14, 92, 28, 75, 60], ⟨347, true, (161161/1000000)⟩⟩, ⟨.polynomial 78, [18, 69, 32, 44, 49, 37, 54], ⟨278, true, (18917/100000)⟩⟩, ⟨.polynomial 79, [34, 70, 7, 0, 9, 38, 60], ⟨178, true, (113843/1000000)⟩⟩, ⟨.polynomial 80, [33, 40, 30, 26, 98, 12, 62], ⟨79, true, (214543/1000000)⟩⟩, ⟨.polynomial 34, [37, 72, 18, 0, 32, 46, 64], ⟨379, true, (34713/200000)⟩⟩, ⟨.polynomial 38, [98, 95, 17], ⟨38, true, (41729/125000)⟩⟩, ⟨.polynomial 39, [99, 8, 6], ⟨39, true, (67069/200000)⟩⟩, ⟨.polynomial 82, [99, 3, 16], ⟨49, true, (200479/500000)⟩⟩]
def state65 : List Endpoint := [⟨49, true, (200479/500000)⟩, ⟨39, true, (67069/200000)⟩, ⟨38, true, (41729/125000)⟩, ⟨379, true, (34713/200000)⟩, ⟨79, true, (214543/1000000)⟩, ⟨178, true, (113843/1000000)⟩, ⟨278, true, (18917/100000)⟩, ⟨347, true, (161161/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 41, [16, 9, 77], ⟨58, true, (450429/1000000)⟩⟩, ⟨.polynomial 42, [24, 94, 87], ⟨235, true, (5644/15625)⟩⟩, ⟨.polynomial 43, [98, 92, 10], ⟨239, true, (297609/1000000)⟩⟩, ⟨.polynomial 44, [21, 96, 86], ⟨245, true, (82991/250000)⟩⟩, ⟨.polynomial 90, [97, 10, 81], ⟨258, true, (37517/100000)⟩⟩, ⟨.polynomial 50, [85, 49, 10], ⟨148, true, (327291/1000000)⟩⟩, ⟨.polynomial 91, [50, 23, 82], ⟨489, true, (306863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 19, 105, 109, 42, 47, 1], ⟨146, true, (205533/500000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (205533/500000)⟩, ⟨489, true, (306863/1000000)⟩, ⟨148, true, (327291/1000000)⟩, ⟨258, true, (37517/100000)⟩, ⟨245, true, (82991/250000)⟩, ⟨239, true, (297609/1000000)⟩, ⟨235, true, (5644/15625)⟩, ⟨58, true, (450429/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 20, 106, 110, 8, 47, 1], ⟨469, true, (15929/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 21, 107, 111, 57, 41, 14], ⟨167, true, (180469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [85, 22, 108, 112, 14, 41, 86], ⟨679, true, (164511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [84, 41, 37, 112, 13, 33], ⟨368, true, (2311/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 42, 38, 113, 111, 26, 91], ⟨169, true, (51361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [86, 99, 29, 56, 117, 11], ⟨237, true, (43851/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [86, 2, 112, 115, 55, 13], ⟨56, true, (197299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [87, 3, 113, 116, 88, 37], ⟨356, false, (271309/500000)⟩⟩]
def state67 : List Endpoint := [⟨356, false, (271309/500000)⟩, ⟨56, true, (197299/1000000)⟩, ⟨237, true, (43851/250000)⟩, ⟨169, true, (51361/500000)⟩, ⟨368, true, (2311/15625)⟩, ⟨679, true, (164511/1000000)⟩, ⟨167, true, (180469/1000000)⟩, ⟨469, true, (15929/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 4, 114, 117, 116, 23, 60], ⟨467, true, (109191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [88, 100, 33, 117, 115, 63, 44], ⟨678, true, (69101/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [88, 98, 66, 118, 20, 106, 39], ⟨378, true, (74239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [86, 11, 111, 43, 52, 100, 98], ⟨569, true, (129169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [87, 100, 52, 38, 59, 33], ⟨479, true, (11677/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [88, 101, 53, 39, 54, 102, 100], ⟨579, true, (65203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [88, 13, 112, 46, 125, 57, 121], ⟨16, true, (1972/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [89, 2, 54, 41, 126, 58, 122], ⟨17, true, (217997/1000000)⟩⟩]
def state68 : List Endpoint := [⟨17, true, (217997/1000000)⟩, ⟨16, true, (1972/15625)⟩, ⟨579, true, (65203/500000)⟩, ⟨479, true, (11677/125000)⟩, ⟨569, true, (129169/500000)⟩, ⟨378, true, (74239/500000)⟩, ⟨678, true, (69101/500000)⟩, ⟨467, true, (109191/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨17, true, (217997/1000000)⟩, ⟨16, true, (1972/15625)⟩, ⟨579, true, (65203/500000)⟩, ⟨479, true, (11677/125000)⟩, ⟨569, true, (129169/500000)⟩, ⟨378, true, (74239/500000)⟩, ⟨678, true, (69101/500000)⟩, ⟨467, true, (109191/1000000)⟩, ⟨356, false, (271309/500000)⟩, ⟨56, true, (197299/1000000)⟩, ⟨237, true, (43851/250000)⟩, ⟨169, true, (51361/500000)⟩, ⟨368, true, (2311/15625)⟩, ⟨679, true, (164511/1000000)⟩, ⟨167, true, (180469/1000000)⟩, ⟨489, true, (306863/1000000)⟩, ⟨148, true, (327291/1000000)⟩, ⟨258, true, (37517/100000)⟩, ⟨245, true, (82991/250000)⟩, ⟨239, true, (297609/1000000)⟩, ⟨39, true, (67069/200000)⟩, ⟨38, true, (41729/125000)⟩, ⟨379, true, (34713/200000)⟩, ⟨178, true, (113843/1000000)⟩, ⟨369, true, (111609/1000000)⟩, ⟨78, true, (201161/1000000)⟩, ⟨69, true, (8171/62500)⟩, ⟨46, true, (13557/100000)⟩, ⟨149, true, (104859/1000000)⟩, ⟨139, true, (135247/1000000)⟩, ⟨248, true, (128551/1000000)⟩, ⟨356, true, (340089/1000000)⟩, ⟨249, true, (22157/31250)⟩, ⟨124, true, (22157/31250)⟩, ⟨35, true, (714589/1000000)⟩, ⟨367, true, (154089/1000000)⟩, ⟨478, true, (1882/15625)⟩, ⟨146, false, (307723/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 25, 26, 27, 29, 32, 33, 34, 35, 37, 38, 43, 54, 63, 64, 65, 66, 68, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 4, 70, 74, 18, 32], ⟨246, true, (8351/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [39, 15, 72, 73, 31, 17, 37], ⟨468, true, (6139/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 60, 37, 68, 36, 11], ⟨57, true, (156289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [11, 61, 38, 69, 32, 62, 14], ⟨179, true, (101907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [44, 6, 26, 70, 72, 66, 19], ⟨478, true, (2409/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [42, 19, 12, 65, 38, 4], ⟨247, true, (2281/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 62, 8, 63, 40, 27, 26], ⟨37, true, (12267/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [46, 63, 9, 64, 16, 85, 33], ⟨67, true, (57407/500000)⟩⟩]
def state69 : List Endpoint := [⟨67, true, (57407/500000)⟩, ⟨37, true, (12267/31250)⟩, ⟨247, true, (2281/15625)⟩, ⟨478, true, (2409/20000)⟩, ⟨179, true, (101907/1000000)⟩, ⟨57, true, (156289/1000000)⟩, ⟨468, true, (6139/40000)⟩, ⟨246, true, (8351/62500)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 64, 10, 65, 39, 20, 32], ⟨367, true, (154517/1000000)⟩⟩, ⟨.polynomial 55, [1, 67], ⟨35, true, (89333/125000)⟩⟩, ⟨.polynomial 56, [81, 17], ⟨124, true, (709041/1000000)⟩⟩, ⟨.polynomial 57, [82, 18], ⟨249, true, (709041/1000000)⟩⟩, ⟨.polynomial 58, [94, 39, 11], ⟨24, true, (181093/500000)⟩⟩, ⟨.polynomial 60, [94, 14, 78], ⟨13, true, (19513/62500)⟩⟩, ⟨.polynomial 61, [95, 92, 26], ⟨38, true, (20869/62500)⟩⟩, ⟨.polynomial 62, [95, 15, 75], ⟨14, true, (403997/1000000)⟩⟩]
def state70 : List Endpoint := [⟨14, true, (403997/1000000)⟩, ⟨38, true, (20869/62500)⟩, ⟨13, true, (19513/62500)⟩, ⟨24, true, (181093/500000)⟩, ⟨249, true, (709041/1000000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨35, true, (89333/125000)⟩, ⟨367, true, (154517/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 83, [13, 41, 73], ⟨58, true, (9009/20000)⟩⟩, ⟨.polynomial 64, [27, 90, 83], ⟨235, true, (90351/250000)⟩⟩, ⟨.polynomial 65, [12, 91, 81], ⟨245, true, (20749/62500)⟩⟩, ⟨.polynomial 67, [93, 89, 23], ⟨259, true, (222169/500000)⟩⟩, ⟨.polynomial 68, [92, 91, 34], ⟨127, true, (366469/1000000)⟩⟩, ⟨.polynomial 69, [92, 91, 34], ⟨279, true, (350511/1000000)⟩⟩, ⟨.polynomial 70, [88, 13, 80], ⟨356, true, (340517/1000000)⟩⟩, ⟨.polynomial 72, [83, 18, 46], ⟨148, true, (327293/1000000)⟩⟩]
def state71 : List Endpoint := [⟨148, true, (327293/1000000)⟩, ⟨356, true, (340517/1000000)⟩, ⟨279, true, (350511/1000000)⟩, ⟨127, true, (366469/1000000)⟩, ⟨259, true, (222169/500000)⟩, ⟨245, true, (20749/62500)⟩, ⟨235, true, (90351/250000)⟩, ⟨58, true, (9009/20000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 73, [19, 27, 80], ⟨489, true, (153433/500000)⟩⟩, ⟨.polynomial 74, [83, 82, 31], ⟨568, true, (162101/500000)⟩⟩, ⟨.polynomial 1, [16, 104, 107, 9, 78], ⟨56, true, (39463/200000)⟩⟩, ⟨.polynomial 3, [104, 57, 102, 16, 70], ⟨234, true, (122609/1000000)⟩⟩, ⟨.polynomial 4, [9, 98, 16, 102, 72], ⟨246, true, (133621/1000000)⟩⟩, ⟨.polynomial 92, [113, 95, 22, 11, 82], ⟨237, true, (175649/1000000)⟩⟩, ⟨.polynomial 5, [20, 98, 15, 99, 84], ⟨358, true, (142087/1000000)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 98, 84], ⟨138, true, (270757/1000000)⟩⟩]
def state72 : List Endpoint := [⟨138, true, (270757/1000000)⟩, ⟨358, true, (142087/1000000)⟩, ⟨237, true, (175649/1000000)⟩, ⟨246, true, (133621/1000000)⟩, ⟨234, true, (122609/1000000)⟩, ⟨56, true, (39463/200000)⟩, ⟨568, true, (162101/500000)⟩, ⟨489, true, (153433/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨138, true, (270757/1000000)⟩, ⟨358, true, (142087/1000000)⟩, ⟨237, true, (175649/1000000)⟩, ⟨246, true, (133621/1000000)⟩, ⟨234, true, (122609/1000000)⟩, ⟨56, true, (39463/200000)⟩, ⟨568, true, (162101/500000)⟩, ⟨489, true, (153433/500000)⟩, ⟨148, true, (327293/1000000)⟩, ⟨356, true, (340517/1000000)⟩, ⟨279, true, (350511/1000000)⟩, ⟨127, true, (366469/1000000)⟩, ⟨259, true, (222169/500000)⟩, ⟨235, true, (90351/250000)⟩, ⟨14, true, (403997/1000000)⟩, ⟨38, true, (20869/62500)⟩, ⟨13, true, (19513/62500)⟩, ⟨24, true, (181093/500000)⟩, ⟨249, true, (709041/1000000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨35, true, (89333/125000)⟩, ⟨367, true, (154517/1000000)⟩, ⟨37, true, (12267/31250)⟩, ⟨478, true, (2409/20000)⟩, ⟨179, true, (101907/1000000)⟩, ⟨468, true, (6139/40000)⟩, ⟨17, true, (217997/1000000)⟩, ⟨16, true, (1972/15625)⟩, ⟨579, true, (65203/500000)⟩, ⟨378, true, (74239/500000)⟩, ⟨467, true, (109191/1000000)⟩, ⟨356, false, (271309/500000)⟩, ⟨169, true, (51361/500000)⟩, ⟨258, true, (37517/100000)⟩, ⟨239, true, (297609/1000000)⟩, ⟨149, true, (104859/1000000)⟩, ⟨146, false, (307723/500000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 32, 33, 34, 37, 39, 40, 43, 49, 51, 60, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 84, [79, 1, 15, 9, 51], ⟨368, true, (74053/500000)⟩⟩, ⟨.polynomial 8, [5, 8, 19, 67, 40], ⟨248, true, (64279/500000)⟩⟩, ⟨.polynomial 85, [21, 32, 5, 60, 38], ⟨247, true, (145987/1000000)⟩⟩, ⟨.polynomial 88, [0, 38, 21, 61, 48], ⟨479, true, (93421/1000000)⟩⟩, ⟨.polynomial 10, [24, 60, 9, 68, 35], ⟨57, true, (31261/200000)⟩⟩, ⟨.polynomial 12, [86, 40, 82, 24, 53], ⟨129, true, (13491/125000)⟩⟩, ⟨.polynomial 13, [22, 63, 83, 71, 53], ⟨139, true, (135283/1000000)⟩⟩, ⟨.polynomial 15, [25, 64, 1, 66, 49], ⟨149, true, (52431/500000)⟩⟩]
def state73 : List Endpoint := [⟨149, true, (52431/500000)⟩, ⟨139, true, (135283/1000000)⟩, ⟨129, true, (13491/125000)⟩, ⟨57, true, (31261/200000)⟩, ⟨479, true, (93421/1000000)⟩, ⟨247, true, (145987/1000000)⟩, ⟨248, true, (64279/500000)⟩, ⟨368, true, (74053/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 76, [80, 23, 14, 90, 41, 87, 59], ⟨268, true, (5607/50000)⟩⟩, ⟨.polynomial 19, [28, 85, 17, 89, 7, 36, 50], ⟨46, true, (135613/1000000)⟩⟩, ⟨.polynomial 20, [2, 90, 4, 0, 28, 37, 55], ⟨69, true, (26187/200000)⟩⟩, ⟨.polynomial 77, [19, 33, 11, 89, 77, 37, 51], ⟨78, true, (201469/1000000)⟩⟩, ⟨.polynomial 93, [75, 24, 44, 25, 5, 84, 55], ⟨369, true, (179/1600)⟩⟩, ⟨.polynomial 30, [33, 36, 14, 91, 28, 74, 59], ⟨347, true, (161209/1000000)⟩⟩, ⟨.polynomial 78, [18, 68, 32, 43, 48, 37, 53], ⟨278, true, (23667/125000)⟩⟩, ⟨.polynomial 79, [34, 69, 7, 0, 9, 38, 59], ⟨178, true, (56933/500000)⟩⟩]
def state74 : List Endpoint := [⟨178, true, (56933/500000)⟩, ⟨278, true, (23667/125000)⟩, ⟨347, true, (161209/1000000)⟩, ⟨369, true, (179/1600)⟩, ⟨78, true, (201469/1000000)⟩, ⟨69, true, (26187/200000)⟩, ⟨46, true, (135613/1000000)⟩, ⟨268, true, (5607/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 80, [33, 40, 30, 26, 97, 12, 61], ⟨79, true, (215249/1000000)⟩⟩, ⟨.polynomial 34, [37, 71, 18, 0, 32, 45, 63], ⟨379, true, (43469/250000)⟩⟩, ⟨.polynomial 35, [98, 8, 21], ⟨24, true, (181117/500000)⟩⟩, ⟨.polynomial 38, [98, 95, 18], ⟨38, true, (167053/500000)⟩⟩, ⟨.polynomial 39, [99, 9, 7], ⟨39, true, (33581/100000)⟩⟩, ⟨.polynomial 82, [99, 4, 17], ⟨49, true, (40167/100000)⟩⟩, ⟨.polynomial 41, [17, 10, 77], ⟨58, true, (225387/500000)⟩⟩, ⟨.polynomial 42, [25, 94, 87], ⟨235, true, (361649/1000000)⟩⟩]
def state75 : List Endpoint := [⟨235, true, (361649/1000000)⟩, ⟨58, true, (225387/500000)⟩, ⟨49, true, (40167/100000)⟩, ⟨39, true, (33581/100000)⟩, ⟨38, true, (167053/500000)⟩, ⟨24, true, (181117/500000)⟩, ⟨379, true, (43469/250000)⟩, ⟨79, true, (215249/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 43, [98, 92, 11], ⟨239, true, (2383/8000)⟩⟩, ⟨.polynomial 90, [96, 10, 80], ⟨258, true, (46917/125000)⟩⟩, ⟨.polynomial 50, [84, 49, 10], ⟨148, true, (81829/250000)⟩⟩, ⟨.polynomial 91, [50, 23, 81], ⟨489, true, (306871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 19, 104, 108, 42, 47, 1], ⟨146, true, (82269/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [82, 20, 105, 109, 7, 47, 1], ⟨469, true, (199197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 21, 106, 110, 56, 41, 14], ⟨167, true, (180879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [84, 22, 107, 111, 14, 41, 85], ⟨679, true, (82377/500000)⟩⟩]
def state76 : List Endpoint := [⟨679, true, (82377/500000)⟩, ⟨167, true, (180879/1000000)⟩, ⟨469, true, (199197/500000)⟩, ⟨146, true, (82269/200000)⟩, ⟨489, true, (306871/1000000)⟩, ⟨148, true, (81829/250000)⟩, ⟨258, true, (46917/125000)⟩, ⟨239, true, (2383/8000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [83, 41, 37, 111, 12, 33], ⟨368, true, (74093/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 42, 38, 112, 110, 26, 90], ⟨169, true, (6421/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [85, 98, 29, 56, 116, 10], ⟨237, true, (175761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [85, 2, 111, 114, 55, 12], ⟨56, true, (19737/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [86, 3, 112, 115, 87, 37], ⟨356, false, (542609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 4, 113, 116, 115, 23, 60], ⟨467, true, (273/2500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [87, 99, 33, 116, 114, 63, 44], ⟨678, true, (27643/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [87, 97, 65, 117, 19, 105, 39], ⟨378, true, (2321/15625)⟩⟩]
def state77 : List Endpoint := [⟨378, true, (2321/15625)⟩, ⟨678, true, (27643/200000)⟩, ⟨467, true, (273/2500)⟩, ⟨356, false, (542609/1000000)⟩, ⟨56, true, (19737/100000)⟩, ⟨237, true, (175761/1000000)⟩, ⟨169, true, (6421/62500)⟩, ⟨368, true, (74093/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨378, true, (2321/15625)⟩, ⟨678, true, (27643/200000)⟩, ⟨467, true, (273/2500)⟩, ⟨356, false, (542609/1000000)⟩, ⟨56, true, (19737/100000)⟩, ⟨237, true, (175761/1000000)⟩, ⟨169, true, (6421/62500)⟩, ⟨368, true, (74093/500000)⟩, ⟨679, true, (82377/500000)⟩, ⟨167, true, (180879/1000000)⟩, ⟨469, true, (199197/500000)⟩, ⟨146, true, (82269/200000)⟩, ⟨489, true, (306871/1000000)⟩, ⟨258, true, (46917/125000)⟩, ⟨239, true, (2383/8000)⟩, ⟨39, true, (33581/100000)⟩, ⟨38, true, (167053/500000)⟩, ⟨24, true, (181117/500000)⟩, ⟨379, true, (43469/250000)⟩, ⟨178, true, (56933/500000)⟩, ⟨369, true, (179/1600)⟩, ⟨78, true, (201469/1000000)⟩, ⟨69, true, (26187/200000)⟩, ⟨149, true, (52431/500000)⟩, ⟨139, true, (135283/1000000)⟩, ⟨479, true, (93421/1000000)⟩, ⟨247, true, (145987/1000000)⟩, ⟨248, true, (64279/500000)⟩, ⟨246, true, (133621/1000000)⟩, ⟨356, true, (340517/1000000)⟩, ⟨279, true, (350511/1000000)⟩, ⟨127, true, (366469/1000000)⟩, ⟨259, true, (222169/500000)⟩, ⟨14, true, (403997/1000000)⟩, ⟨124, true, (709041/1000000)⟩, ⟨35, true, (89333/125000)⟩, ⟨367, true, (154517/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13662174481/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 24, 27, 28, 29, 32, 33, 36, 37, 38, 43, 49, 50, 51, 52, 54, 59, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 11, 69, 28, 32, 58, 56], ⟨569, true, (259173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 58, 32, 27, 33, 59, 57], ⟨579, true, (130569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [46, 12, 69, 30, 82, 35, 78], ⟨16, true, (25267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 28, 33, 29, 83, 36, 79], ⟨17, true, (218637/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [46, 3, 71, 75, 49, 65, 27], ⟨146, false, (123089/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 60, 41, 68, 40, 9], ⟨57, true, (156317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 61, 42, 69, 30, 62, 12], ⟨179, true, (20383/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [45, 5, 25, 70, 72, 66, 19], ⟨478, true, (120451/1000000)⟩⟩]
def state78 : List Endpoint := [⟨478, true, (120451/1000000)⟩, ⟨179, true, (20383/200000)⟩, ⟨57, true, (156317/1000000)⟩, ⟨146, false, (123089/200000)⟩, ⟨17, true, (218637/1000000)⟩, ⟨16, true, (25267/200000)⟩, ⟨579, true, (130569/1000000)⟩, ⟨569, true, (259173/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 17, 10, 65, 42, 36], ⟨247, true, (72999/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [46, 62, 7, 63, 44, 25, 24], ⟨37, true, (24551/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [47, 63, 8, 64, 14, 85, 32], ⟨67, true, (14357/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 64, 9, 65, 40, 18, 31], ⟨367, true, (154821/1000000)⟩⟩, ⟨.polynomial 55, [1, 67], ⟨35, true, (357353/500000)⟩⟩, ⟨.polynomial 56, [81, 15], ⟨124, true, (14181/20000)⟩⟩, ⟨.polynomial 57, [82, 16], ⟨249, true, (14181/20000)⟩⟩, ⟨.polynomial 60, [93, 12, 77], ⟨13, true, (62467/200000)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (62467/200000)⟩, ⟨249, true, (14181/20000)⟩, ⟨124, true, (14181/20000)⟩, ⟨35, true, (357353/500000)⟩, ⟨367, true, (154821/1000000)⟩, ⟨67, true, (14357/125000)⟩, ⟨37, true, (24551/62500)⟩, ⟨247, true, (72999/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 61, [94, 91, 23], ⟨38, true, (167093/500000)⟩⟩, ⟨.polynomial 62, [94, 13, 74], ⟨14, true, (404637/1000000)⟩⟩, ⟨.polynomial 83, [12, 39, 72], ⟨58, true, (225393/500000)⟩⟩, ⟨.polynomial 64, [24, 89, 82], ⟨235, true, (361761/1000000)⟩⟩, ⟨.polynomial 65, [11, 90, 80], ⟨245, true, (165999/500000)⟩⟩, ⟨.polynomial 67, [92, 88, 20], ⟨259, true, (445173/1000000)⟩⟩, ⟨.polynomial 68, [91, 90, 31], ⟨127, true, (366879/1000000)⟩⟩, ⟨.polynomial 69, [91, 90, 31], ⟨279, true, (175377/500000)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (175377/500000)⟩, ⟨127, true, (366879/1000000)⟩, ⟨259, true, (445173/1000000)⟩, ⟨245, true, (165999/500000)⟩, ⟨235, true, (361761/1000000)⟩, ⟨58, true, (225393/500000)⟩, ⟨14, true, (404637/1000000)⟩, ⟨38, true, (167093/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 70, [87, 12, 79], ⟨356, true, (340821/1000000)⟩⟩, ⟨.polynomial 72, [82, 17, 44], ⟨148, true, (327317/1000000)⟩⟩, ⟨.polynomial 73, [18, 51, 79], ⟨489, true, (38359/125000)⟩⟩, ⟨.polynomial 74, [82, 81, 28], ⟨568, true, (64843/200000)⟩⟩, ⟨.polynomial 1, [15, 103, 106, 9, 77], ⟨56, true, (197379/1000000)⟩⟩, ⟨.polynomial 3, [103, 56, 101, 15, 70], ⟨234, true, (30653/250000)⟩⟩, ⟨.polynomial 4, [9, 97, 15, 101, 72], ⟨246, true, (16703/125000)⟩⟩, ⟨.polynomial 92, [112, 94, 21, 11, 81], ⟨237, true, (175927/1000000)⟩⟩]
def state81 : List Endpoint := [⟨237, true, (175927/1000000)⟩, ⟨246, true, (16703/125000)⟩, ⟨234, true, (30653/250000)⟩, ⟨56, true, (197379/1000000)⟩, ⟨568, true, (64843/200000)⟩, ⟨489, true, (38359/125000)⟩, ⟨148, true, (327317/1000000)⟩, ⟨356, true, (340821/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨237, true, (175927/1000000)⟩, ⟨246, true, (16703/125000)⟩, ⟨234, true, (30653/250000)⟩, ⟨56, true, (197379/1000000)⟩, ⟨568, true, (64843/200000)⟩, ⟨489, true, (38359/125000)⟩, ⟨148, true, (327317/1000000)⟩, ⟨356, true, (340821/1000000)⟩, ⟨279, true, (175377/500000)⟩, ⟨127, true, (366879/1000000)⟩, ⟨259, true, (445173/1000000)⟩, ⟨235, true, (361761/1000000)⟩, ⟨14, true, (404637/1000000)⟩, ⟨38, true, (167093/500000)⟩, ⟨13, true, (62467/200000)⟩, ⟨249, true, (14181/20000)⟩, ⟨124, true, (14181/20000)⟩, ⟨35, true, (357353/500000)⟩, ⟨37, true, (24551/62500)⟩, ⟨478, true, (120451/1000000)⟩, ⟨179, true, (20383/200000)⟩, ⟨146, false, (123089/200000)⟩, ⟨17, true, (218637/1000000)⟩, ⟨16, true, (25267/200000)⟩, ⟨579, true, (130569/1000000)⟩, ⟨378, true, (2321/15625)⟩, ⟨467, true, (273/2500)⟩, ⟨356, false, (542609/1000000)⟩, ⟨169, true, (6421/62500)⟩, ⟨258, true, (46917/125000)⟩, ⟨239, true, (2383/8000)⟩, ⟨24, true, (181117/500000)⟩, ⟨149, true, (52431/500000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 22, 24, 25, 27, 28, 29, 30, 32, 34, 35, 38, 45, 46, 49, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 5, [17, 60, 13, 61, 47], ⟨358, true, (71071/500000)⟩⟩, ⟨.polynomial 6, [15, 0, 14, 60, 47], ⟨138, true, (270983/1000000)⟩⟩, ⟨.polynomial 84, [75, 1, 15, 9, 48], ⟨368, true, (74171/500000)⟩⟩, ⟨.polynomial 8, [5, 8, 18, 63, 38], ⟨248, true, (64281/500000)⟩⟩, ⟨.polynomial 85, [20, 30, 5, 57, 25], ⟨247, true, (73/500)⟩⟩, ⟨.polynomial 88, [0, 37, 20, 58, 46], ⟨479, true, (5839/62500)⟩⟩, ⟨.polynomial 10, [23, 57, 9, 64, 33], ⟨57, true, (78163/500000)⟩⟩, ⟨.polynomial 12, [82, 39, 78, 23, 51], ⟨129, true, (10793/100000)⟩⟩]
def state82 : List Endpoint := [⟨129, true, (10793/100000)⟩, ⟨57, true, (78163/500000)⟩, ⟨479, true, (5839/62500)⟩, ⟨247, true, (73/500)⟩, ⟨248, true, (64281/500000)⟩, ⟨368, true, (74171/500000)⟩, ⟨138, true, (270983/1000000)⟩, ⟨358, true, (71071/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 13, [22, 60, 79, 67, 51], ⟨139, true, (135303/1000000)⟩⟩, ⟨.polynomial 15, [24, 61, 1, 63, 47], ⟨149, true, (104863/1000000)⟩⟩, ⟨.polynomial 76, [76, 23, 14, 86, 39, 83, 56], ⟨268, true, (11219/100000)⟩⟩, ⟨.polynomial 19, [27, 81, 17, 85, 7, 34, 48], ⟨46, true, (33909/250000)⟩⟩, ⟨.polynomial 20, [2, 86, 4, 0, 27, 35, 53], ⟨69, true, (131043/1000000)⟩⟩, ⟨.polynomial 77, [19, 31, 11, 85, 73, 35, 49], ⟨78, true, (201677/1000000)⟩⟩, ⟨.polynomial 93, [71, 24, 42, 25, 5, 80, 53], ⟨369, true, (14003/125000)⟩⟩, ⟨.polynomial 30, [32, 34, 14, 87, 28, 71, 57], ⟨347, true, (32251/200000)⟩⟩]
def state83 : List Endpoint := [⟨347, true, (32251/200000)⟩, ⟨369, true, (14003/125000)⟩, ⟨78, true, (201677/1000000)⟩, ⟨69, true, (131043/1000000)⟩, ⟨46, true, (33909/250000)⟩, ⟨268, true, (11219/100000)⟩, ⟨149, true, (104863/1000000)⟩, ⟨139, true, (135303/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 78, [18, 65, 31, 41, 46, 35, 51], ⟨278, true, (47359/250000)⟩⟩, ⟨.polynomial 79, [33, 66, 7, 0, 9, 36, 57], ⟨178, true, (2847/25000)⟩⟩, ⟨.polynomial 80, [49, 38, 30, 26, 93, 12, 59], ⟨79, true, (215629/1000000)⟩⟩, ⟨.polynomial 34, [36, 68, 18, 0, 32, 43, 61], ⟨379, true, (6963/40000)⟩⟩, ⟨.polynomial 38, [93, 90, 17], ⟨38, true, (167171/500000)⟩⟩, ⟨.polynomial 39, [94, 8, 6], ⟨39, true, (336067/1000000)⟩⟩, ⟨.polynomial 82, [94, 3, 16], ⟨49, true, (402053/1000000)⟩⟩, ⟨.polynomial 41, [16, 9, 73], ⟨58, true, (451003/1000000)⟩⟩]
def state84 : List Endpoint := [⟨58, true, (451003/1000000)⟩, ⟨49, true, (402053/1000000)⟩, ⟨39, true, (336067/1000000)⟩, ⟨38, true, (167171/500000)⟩, ⟨379, true, (6963/40000)⟩, ⟨79, true, (215629/1000000)⟩, ⟨178, true, (2847/25000)⟩, ⟨278, true, (47359/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 42, [24, 89, 82], ⟨235, true, (361927/1000000)⟩⟩, ⟨.polynomial 43, [93, 87, 10], ⟨239, true, (37253/125000)⟩⟩, ⟨.polynomial 50, [79, 45, 8], ⟨148, true, (327331/1000000)⟩⟩, ⟨.polynomial 91, [46, 21, 76], ⟨489, true, (491/1600)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 17, 98, 102, 40, 44, 1], ⟨146, true, (823/2000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [77, 18, 99, 103, 6, 44, 1], ⟨469, true, (398489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 19, 100, 104, 52, 39, 12], ⟨167, true, (181107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [79, 20, 101, 105, 12, 39, 80], ⟨679, true, (16489/100000)⟩⟩]
def state85 : List Endpoint := [⟨679, true, (16489/100000)⟩, ⟨167, true, (181107/1000000)⟩, ⟨469, true, (398489/1000000)⟩, ⟨146, true, (823/2000)⟩, ⟨489, true, (491/1600)⟩, ⟨148, true, (327331/1000000)⟩, ⟨239, true, (37253/125000)⟩, ⟨235, true, (361927/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨679, true, (16489/100000)⟩, ⟨167, true, (181107/1000000)⟩, ⟨469, true, (398489/1000000)⟩, ⟨146, true, (823/2000)⟩, ⟨489, true, (491/1600)⟩, ⟨239, true, (37253/125000)⟩, ⟨235, true, (361927/1000000)⟩, ⟨58, true, (451003/1000000)⟩, ⟨39, true, (336067/1000000)⟩, ⟨38, true, (167171/500000)⟩, ⟨379, true, (6963/40000)⟩, ⟨178, true, (2847/25000)⟩, ⟨347, true, (32251/200000)⟩, ⟨369, true, (14003/125000)⟩, ⟨69, true, (131043/1000000)⟩, ⟨149, true, (104863/1000000)⟩, ⟨139, true, (135303/1000000)⟩, ⟨57, true, (78163/500000)⟩, ⟨479, true, (5839/62500)⟩, ⟨247, true, (73/500)⟩, ⟨248, true, (64281/500000)⟩, ⟨138, true, (270983/1000000)⟩, ⟨358, true, (71071/500000)⟩, ⟨246, true, (16703/125000)⟩, ⟨56, true, (197379/1000000)⟩, ⟨356, true, (340821/1000000)⟩, ⟨279, true, (175377/500000)⟩, ⟨127, true, (366879/1000000)⟩, ⟨259, true, (445173/1000000)⟩, ⟨14, true, (404637/1000000)⟩, ⟨124, true, (14181/20000)⟩, ⟨35, true, (357353/500000)⟩, ⟨37, true, (24551/62500)⟩, ⟨478, true, (120451/1000000)⟩, ⟨146, false, (123089/200000)⟩, ⟨17, true, (218637/1000000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨359, false, (14491/20000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 16, 17, 19, 22, 23, 25, 26, 27, 28, 30, 31, 33, 35, 39, 40, 41, 42, 44, 48, 49, 50, 51, 53, 54, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [47, 25, 24, 72, 9, 22], ⟨368, true, (37101/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 26, 25, 73, 71, 17, 53], ⟨169, true, (102743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [49, 60, 19, 34, 77, 8], ⟨237, true, (176003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [49, 2, 72, 75, 34, 10], ⟨56, true, (24677/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 3, 73, 76, 75, 16, 37], ⟨467, true, (13651/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [50, 58, 40, 76, 14, 65, 26], ⟨378, true, (29721/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 9, 70, 29, 34, 60, 58], ⟨569, true, (25963/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 60, 34, 26, 35, 61, 59], ⟨579, true, (65329/500000)⟩⟩]
def state86 : List Endpoint := [⟨579, true, (65329/500000)⟩, ⟨569, true, (25963/100000)⟩, ⟨378, true, (29721/200000)⟩, ⟨467, true, (13651/125000)⟩, ⟨56, true, (24677/125000)⟩, ⟨237, true, (176003/1000000)⟩, ⟨169, true, (102743/1000000)⟩, ⟨368, true, (37101/250000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 10, 70, 31, 82, 37, 78], ⟨16, true, (126403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 27, 35, 28, 83, 38, 79], ⟨17, true, (218983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [47, 2, 20, 68, 70, 65, 14], ⟨478, true, (30113/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [45, 12, 6, 64, 41, 34], ⟨247, true, (146009/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 61, 4, 62, 43, 21, 20], ⟨37, true, (196513/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [49, 62, 5, 63, 9, 82, 27], ⟨67, true, (359/3125)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 63, 6, 64, 39, 13, 27], ⟨367, true, (77507/500000)⟩⟩, ⟨.polynomial 55, [1, 66], ⟨35, true, (71473/100000)⟩⟩]
def state87 : List Endpoint := [⟨35, true, (71473/100000)⟩, ⟨367, true, (77507/500000)⟩, ⟨67, true, (359/3125)⟩, ⟨37, true, (196513/500000)⟩, ⟨247, true, (146009/1000000)⟩, ⟨478, true, (30113/250000)⟩, ⟨17, true, (218983/1000000)⟩, ⟨16, true, (126403/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨35, true, (71473/100000)⟩, ⟨367, true, (77507/500000)⟩, ⟨37, true, (196513/500000)⟩, ⟨247, true, (146009/1000000)⟩, ⟨478, true, (30113/250000)⟩, ⟨17, true, (218983/1000000)⟩, ⟨16, true, (126403/1000000)⟩, ⟨569, true, (25963/100000)⟩, ⟨378, true, (29721/200000)⟩, ⟨467, true, (13651/125000)⟩, ⟨237, true, (176003/1000000)⟩, ⟨169, true, (102743/1000000)⟩, ⟨368, true, (37101/250000)⟩, ⟨679, true, (16489/100000)⟩, ⟨167, true, (181107/1000000)⟩, ⟨239, true, (37253/125000)⟩, ⟨178, true, (2847/25000)⟩, ⟨149, true, (104863/1000000)⟩, ⟨479, true, (5839/62500)⟩, ⟨248, true, (64281/500000)⟩, ⟨146, false, (123089/200000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨15, false, (15024255629/25000000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 21, 27, 31, 34, 36, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 56, [45, 9], ⟨124, true, (354529/500000)⟩⟩, ⟨.polynomial 57, [46, 10], ⟨249, true, (354529/500000)⟩⟩, ⟨.polynomial 60, [56, 8, 41], ⟨13, true, (312403/1000000)⟩⟩, ⟨.polynomial 61, [57, 54, 15], ⟨38, true, (83601/250000)⟩⟩, ⟨.polynomial 62, [57, 9, 40], ⟨14, true, (404983/1000000)⟩⟩, ⟨.polynomial 64, [15, 52, 45], ⟨235, true, (362003/1000000)⟩⟩, ⟨.polynomial 65, [9, 53, 44], ⟨245, true, (332009/1000000)⟩⟩, ⟨.polynomial 67, [55, 51, 14], ⟨259, true, (44563/100000)⟩⟩]
def state88 : List Endpoint := [⟨259, true, (44563/100000)⟩, ⟨245, true, (332009/1000000)⟩, ⟨235, true, (362003/1000000)⟩, ⟨14, true, (404983/1000000)⟩, ⟨38, true, (83601/250000)⟩, ⟨13, true, (312403/1000000)⟩, ⟨249, true, (354529/500000)⟩, ⟨124, true, (354529/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 68, [54, 53, 22], ⟨127, true, (367107/1000000)⟩⟩, ⟨.polynomial 69, [54, 53, 22], ⟨279, true, (35089/100000)⟩⟩, ⟨.polynomial 70, [50, 11, 44], ⟨356, true, (170507/500000)⟩⟩, ⟨.polynomial 72, [47, 15, 27], ⟨148, true, (81833/250000)⟩⟩, ⟨.polynomial 73, [16, 30, 44], ⟨489, true, (76719/250000)⟩⟩, ⟨.polynomial 3, [63, 32, 62, 12, 36], ⟨234, true, (61307/500000)⟩⟩, ⟨.polynomial 4, [7, 58, 12, 62, 38], ⟨246, true, (66813/500000)⟩⟩, ⟨.polynomial 92, [72, 55, 17, 9, 45], ⟨237, true, (176127/1000000)⟩⟩]
def state89 : List Endpoint := [⟨237, true, (176127/1000000)⟩, ⟨246, true, (66813/500000)⟩, ⟨234, true, (61307/500000)⟩, ⟨489, true, (76719/250000)⟩, ⟨148, true, (81833/250000)⟩, ⟨356, true, (170507/500000)⟩, ⟨279, true, (35089/100000)⟩, ⟨127, true, (367107/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 5, [16, 58, 12, 59, 47], ⟨358, true, (142183/1000000)⟩⟩, ⟨.polynomial 84, [71, 0, 13, 6, 47], ⟨368, true, (148509/1000000)⟩⟩, ⟨.polynomial 8, [4, 5, 16, 60, 40], ⟨248, true, (32141/250000)⟩⟩, ⟨.polynomial 85, [18, 28, 4, 55, 39], ⟨247, true, (146011/1000000)⟩⟩, ⟨.polynomial 88, [0, 37, 18, 56, 47], ⟨479, true, (46713/500000)⟩⟩, ⟨.polynomial 12, [77, 38, 73, 20, 50], ⟨129, true, (107931/1000000)⟩⟩, ⟨.polynomial 13, [19, 57, 74, 63, 50], ⟨139, true, (135313/1000000)⟩⟩, ⟨.polynomial 15, [21, 58, 1, 60, 47], ⟨149, true, (20973/200000)⟩⟩]
def state90 : List Endpoint := [⟨149, true, (20973/200000)⟩, ⟨139, true, (135313/1000000)⟩, ⟨129, true, (107931/1000000)⟩, ⟨479, true, (46713/500000)⟩, ⟨247, true, (146011/1000000)⟩, ⟨248, true, (32141/250000)⟩, ⟨368, true, (148509/1000000)⟩, ⟨358, true, (142183/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨149, true, (20973/200000)⟩, ⟨139, true, (135313/1000000)⟩, ⟨129, true, (107931/1000000)⟩, ⟨479, true, (46713/500000)⟩, ⟨247, true, (146011/1000000)⟩, ⟨248, true, (32141/250000)⟩, ⟨368, true, (148509/1000000)⟩, ⟨237, true, (176127/1000000)⟩, ⟨234, true, (61307/500000)⟩, ⟨148, true, (81833/250000)⟩, ⟨356, true, (170507/500000)⟩, ⟨279, true, (35089/100000)⟩, ⟨127, true, (367107/1000000)⟩, ⟨259, true, (44563/100000)⟩, ⟨235, true, (362003/1000000)⟩, ⟨14, true, (404983/1000000)⟩, ⟨249, true, (354529/500000)⟩, ⟨124, true, (354529/500000)⟩, ⟨35, true, (71473/100000)⟩, ⟨478, true, (30113/250000)⟩, ⟨16, true, (126403/1000000)⟩, ⟨378, true, (29721/200000)⟩, ⟨169, true, (102743/1000000)⟩, ⟨239, true, (37253/125000)⟩, ⟨589, false, (302757898179/500000000000)⟩, ⟨349, false, (805586320841/1000000000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨125, false, (101707613923/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 28, 30, 32, 35, 39, 45, 46, 47, 49, 50, 51, 56, 57, 59, 60, 61, 63, 64, 66, 68, 71, 72, 75, 76, 78, 79, 80] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 19, [17, 41, 9, 44, 5, 20, 26], ⟨46, true, (2713/20000)⟩⟩, ⟨.polynomial 20, [1, 45, 3, 0, 17, 21, 30], ⟨69, true, (65551/500000)⟩⟩, ⟨.polynomial 93, [37, 15, 24, 16, 3, 42, 29], ⟨369, true, (112111/1000000)⟩⟩, ⟨.polynomial 78, [11, 33, 19, 24, 26, 22, 28], ⟨278, true, (94757/500000)⟩⟩, ⟨.polynomial 79, [21, 34, 4, 0, 6, 23, 32], ⟨178, true, (113891/1000000)⟩⟩, ⟨.polynomial 38, [48, 46, 11], ⟨38, true, (334509/1000000)⟩⟩, ⟨.polynomial 39, [49, 4, 3], ⟨39, true, (336213/1000000)⟩⟩, ⟨.polynomial 42, [14, 46, 43], ⟨235, true, (362127/1000000)⟩⟩]
def state91 : List Endpoint := [⟨235, true, (362127/1000000)⟩, ⟨39, true, (336213/1000000)⟩, ⟨38, true, (334509/1000000)⟩, ⟨178, true, (113891/1000000)⟩, ⟨278, true, (94757/500000)⟩, ⟨369, true, (112111/1000000)⟩, ⟨69, true, (65551/500000)⟩, ⟨46, true, (2713/20000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 50, [41, 27, 3], ⟨148, true, (327343/1000000)⟩⟩, ⟨.polynomial 91, [28, 12, 39], ⟨489, true, (153439/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [39, 43, 22, 14, 23, 44, 42], ⟨579, true, (130707/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [35, 41, 0, 42, 29, 5, 4], ⟨37, true, (24573/62500)⟩⟩]
def state92 : List Endpoint := [⟨37, true, (24573/62500)⟩, ⟨579, true, (130707/1000000)⟩, ⟨489, true, (153439/500000)⟩, ⟨148, true, (327343/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-334509/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-71473/100000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-404983/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-362127/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-354529/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-44563/100000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-153439/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-327343/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-24573/62500),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-35089/100000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-170507/500000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (334509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((334509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (71473/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((71473/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (404983/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((404983/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (362127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((362127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (354529/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((354529/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (44563/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((44563/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨489, true, (153439/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((153439/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (327343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((327343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (24573/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((24573/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (35089/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((35089/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (170507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((170507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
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

def terminalBox : Box := [((180153/1000000),(465161/1000000)), ((134301/1000000),(486881/1000000)), ((298727/500000),(423157/500000)), ((506771/1000000),(423157/500000)), ((579789/1000000),(423157/500000)), ((581921/1000000),(869411/1000000)), ((227159/1000000),(101273/200000)), ((180153/1000000),(197533/500000)), ((485049/1000000),(37769/50000)), ((60447/125000),(191699/250000)), ((411313/500000),1), ((243881/1000000),(252339/500000)), ((134301/1000000),(201689/500000)), ((199561/250000),1)]

def box0 : Box := [((85167/500000),(466671/1000000)), ((132607/1000000),(247393/500000)), ((579613/1000000),(856913/1000000)), ((343/800),(856913/1000000)), ((56141/100000),(856913/1000000)), ((575317/1000000),(435827/500000)), ((225313/1000000),(271133/500000)), ((85167/500000),(433521/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(772581/1000000)), ((779609/1000000),1), ((13587/62500),(559483/1000000)), ((132607/1000000),(17151/40000)), ((394587/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(132607/1000000)⟩, ⟨1,11,true,(13587/62500)⟩, ⟨2,2,true,(579613/1000000)⟩, ⟨3,0,false,(466671/1000000)⟩, ⟨3,5,true,(575317/1000000)⟩, ⟨4,12,true,(132607/1000000)⟩, ⟨5,1,false,(247393/500000)⟩, ⟨6,13,true,(394587/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((85167/500000),(466671/1000000)), ((132607/1000000),(247393/500000)), ((579613/1000000),(854579/1000000)), ((230163/500000),(856913/1000000)), ((578237/1000000),(856913/1000000)), ((575317/1000000),(435827/500000)), ((225313/1000000),(271133/500000)), ((85167/500000),(433521/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(772581/1000000)), ((79479/100000),1), ((13587/62500),(133149/250000)), ((132607/1000000),(411283/1000000)), ((394587/500000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(578237/1000000)⟩, ⟨7,12,false,(411283/1000000)⟩, ⟨8,2,false,(854579/1000000)⟩, ⟨8,3,true,(54827/125000)⟩, ⟨8,10,true,(79479/100000)⟩, ⟨9,11,false,(134243/250000)⟩, ⟨10,3,true,(230163/500000)⟩, ⟨10,11,false,(133149/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((85167/500000),(466671/1000000)), ((132607/1000000),(247393/500000)), ((579613/1000000),(854579/1000000)), ((230163/500000),(856913/1000000)), ((578237/1000000),(856913/1000000)), ((575317/1000000),(435801/500000)), ((225607/1000000),(271133/500000)), ((6843/40000),(20471/50000)), ((483497/1000000),(763381/1000000)), ((478249/1000000),(386011/500000)), ((79479/100000),1), ((13587/62500),(133149/250000)), ((132607/1000000),(411283/1000000)), ((394587/500000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(435801/500000)⟩, ⟨12,9,false,(386011/500000)⟩, ⟨13,7,true,(6843/40000)⟩, ⟨14,7,false,(20471/50000)⟩, ⟨15,6,true,(225607/1000000)⟩, ⟨16,8,false,(763381/1000000)⟩, ⟨17,9,true,(478249/1000000)⟩, ⟨18,8,true,(483497/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6843/40000),(466671/1000000)), ((26539/200000),(247393/500000)), ((579613/1000000),(854579/1000000)), ((230163/500000),(854579/1000000)), ((578237/1000000),(854579/1000000)), ((575317/1000000),(871187/1000000)), ((225607/1000000),(514521/1000000)), ((6843/40000),(20471/50000)), ((483497/1000000),(763381/1000000)), ((478249/1000000),(386011/500000)), ((79479/100000),1), ((13587/62500),(129877/250000)), ((26539/200000),(411283/1000000)), ((394587/500000),1)]
def cutGroup3 : List Cut := [⟨19,6,false,(514521/1000000)⟩, ⟨20,4,false,(854579/1000000)⟩, ⟨21,5,false,(871187/1000000)⟩, ⟨22,12,true,(26539/200000)⟩, ⟨23,1,true,(26539/200000)⟩, ⟨24,0,true,(6843/40000)⟩, ⟨25,3,false,(854579/1000000)⟩, ⟨26,11,false,(129877/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6843/40000),(116551/250000)), ((26567/200000),(123113/250000)), ((592359/1000000),(854579/1000000)), ((230163/500000),(854579/1000000)), ((578237/1000000),(854579/1000000)), ((288029/500000),(871187/1000000)), ((225607/1000000),(514521/1000000)), ((6843/40000),(20471/50000)), ((483497/1000000),(763381/1000000)), ((478249/1000000),(386011/500000)), ((79479/100000),1), ((238653/1000000),(129877/250000)), ((26567/200000),(411283/1000000)), ((197881/250000),1)]
def cutGroup4 : List Cut := [⟨0,1,true,(26567/200000)⟩, ⟨1,11,true,(238653/1000000)⟩, ⟨2,2,true,(592359/1000000)⟩, ⟨3,0,false,(116551/250000)⟩, ⟨3,5,true,(288029/500000)⟩, ⟨4,12,true,(26567/200000)⟩, ⟨5,1,false,(123113/250000)⟩, ⟨6,13,true,(197881/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6843/40000),(116551/250000)), ((26567/200000),(123113/250000)), ((592359/1000000),(53063/62500)), ((49673/100000),(854579/1000000)), ((115693/200000),(854579/1000000)), ((288029/500000),(435573/500000)), ((225607/1000000),(514521/1000000)), ((6843/40000),(20471/50000)), ((483497/1000000),(763381/1000000)), ((478249/1000000),(386011/500000)), ((815023/1000000),1), ((238653/1000000),(129877/250000)), ((26567/200000),(408949/1000000)), ((197881/250000),1)]
def cutGroup5 : List Cut := [⟨7,4,true,(115693/200000)⟩, ⟨7,12,false,(408949/1000000)⟩, ⟨8,2,false,(53063/62500)⟩, ⟨8,3,true,(233397/500000)⟩, ⟨8,10,true,(815023/1000000)⟩, ⟨9,3,true,(96411/200000)⟩, ⟨10,3,true,(49673/100000)⟩, ⟨11,5,false,(435573/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6843/40000),(116551/250000)), ((26567/200000),(123113/250000)), ((592359/1000000),(53063/62500)), ((49673/100000),(854579/1000000)), ((115693/200000),(854579/1000000)), ((288029/500000),(435573/500000)), ((45167/200000),(255113/500000)), ((88469/500000),(400631/1000000)), ((19349/40000),(760299/1000000)), ((96193/200000),(96267/125000)), ((815023/1000000),1), ((238653/1000000),(129877/250000)), ((26567/200000),(408949/1000000)), ((197881/250000),1)]
def cutGroup6 : List Cut := [⟨12,9,false,(96267/125000)⟩, ⟨13,7,true,(88469/500000)⟩, ⟨14,7,false,(400631/1000000)⟩, ⟨15,6,true,(45167/200000)⟩, ⟨16,8,false,(760299/1000000)⟩, ⟨17,9,true,(96193/200000)⟩, ⟨18,8,true,(19349/40000)⟩, ⟨19,6,false,(255113/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((88469/500000),(116551/250000)), ((134159/1000000),(123113/250000)), ((592359/1000000),(53063/62500)), ((49673/100000),(53063/62500)), ((115693/200000),(53063/62500)), ((288029/500000),(13596/15625)), ((45167/200000),(255113/500000)), ((88469/500000),(400631/1000000)), ((19349/40000),(760299/1000000)), ((96193/200000),(96267/125000)), ((815023/1000000),1), ((238653/1000000),(127513/250000)), ((66517/500000),(408949/1000000)), ((197881/250000),1)]
def cutGroup7 : List Cut := [⟨20,4,false,(53063/62500)⟩, ⟨21,5,false,(13596/15625)⟩, ⟨22,12,true,(66517/500000)⟩, ⟨23,1,true,(66517/500000)⟩, ⟨24,0,true,(88469/500000)⟩, ⟨25,3,false,(53063/62500)⟩, ⟨26,11,false,(127513/250000)⟩, ⟨0,1,true,(134159/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((88469/500000),(465161/1000000)), ((134159/1000000),(486881/1000000)), ((298727/500000),(53063/62500)), ((49673/100000),(53063/62500)), ((579789/1000000),(53063/62500)), ((581921/1000000),(13596/15625)), ((45167/200000),(255113/500000)), ((88469/500000),(400631/1000000)), ((19349/40000),(760299/1000000)), ((96193/200000),(96267/125000)), ((815023/1000000),1), ((243881/1000000),(127513/250000)), ((134159/1000000),(408949/1000000)), ((199561/250000),1)]
def cutGroup8 : List Cut := [⟨1,11,true,(243881/1000000)⟩, ⟨2,2,true,(298727/500000)⟩, ⟨3,0,false,(465161/1000000)⟩, ⟨3,5,true,(581921/1000000)⟩, ⟨4,12,true,(134159/1000000)⟩, ⟨5,1,false,(486881/1000000)⟩, ⟨6,13,true,(199561/250000)⟩, ⟨7,4,true,(579789/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((88469/500000),(465161/1000000)), ((134159/1000000),(486881/1000000)), ((298727/500000),(423157/500000)), ((506771/1000000),(53063/62500)), ((579789/1000000),(53063/62500)), ((581921/1000000),(869903/1000000)), ((45167/200000),(255113/500000)), ((180153/1000000),(197533/500000)), ((19349/40000),(760299/1000000)), ((96193/200000),(191699/250000)), ((411313/500000),1), ((243881/1000000),(127513/250000)), ((134159/1000000),(201689/500000)), ((199561/250000),1)]
def cutGroup9 : List Cut := [⟨7,12,false,(201689/500000)⟩, ⟨8,2,false,(423157/500000)⟩, ⟨8,10,true,(411313/500000)⟩, ⟨10,3,true,(506771/1000000)⟩, ⟨11,5,false,(869903/1000000)⟩, ⟨12,9,false,(191699/250000)⟩, ⟨13,7,true,(180153/1000000)⟩, ⟨14,7,false,(197533/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((88469/500000),(465161/1000000)), ((134159/1000000),(486881/1000000)), ((298727/500000),(423157/500000)), ((506771/1000000),(53063/62500)), ((579789/1000000),(423157/500000)), ((581921/1000000),(869411/1000000)), ((227159/1000000),(101273/200000)), ((180153/1000000),(197533/500000)), ((485049/1000000),(37769/50000)), ((60447/125000),(191699/250000)), ((411313/500000),1), ((243881/1000000),(127513/250000)), ((134301/1000000),(201689/500000)), ((199561/250000),1)]
def cutGroup10 : List Cut := [⟨15,6,true,(227159/1000000)⟩, ⟨16,8,false,(37769/50000)⟩, ⟨17,9,true,(60447/125000)⟩, ⟨18,8,true,(485049/1000000)⟩, ⟨19,6,false,(101273/200000)⟩, ⟨20,4,false,(423157/500000)⟩, ⟨21,5,false,(869411/1000000)⟩, ⟨22,12,true,(134301/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,1,true,(134301/1000000)⟩, ⟨24,0,true,(180153/1000000)⟩, ⟨25,3,false,(423157/500000)⟩, ⟨26,11,false,(252339/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  exact coordinate_bounds p hbox hs hstate92


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-236627993299/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10742751471/200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1470169367/100000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-39888653037/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1826962543/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((63768701667/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9706271319/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4818505841/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-8411015911/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-595206681/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-42105386973/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-74481841421/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((76137131581/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((1745984337/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-35629490809/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,6,0) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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

def seeds : List Endpoint := [⟨589, false, (569373630163/1000000000000)⟩, ⟨158, false, (8802087307/12500000000)⟩, ⟨489, false, (548785546231/1000000000000)⟩, ⟨148, false, (303264903639/500000000000)⟩, ⟨139, false, (73570029993/125000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨235, false, (712013/1000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨13, false, (145832173753/250000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨27, false, (99646733323/200000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (24596238903/62500000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (64515611883/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (99944351843/250000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (93823057643/250000000000)⟩, ⟨29, true, (26801241861/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (569373630163/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((569373630163/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (8802087307/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((8802087307/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (548785546231/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((548785546231/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (303264903639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((303264903639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (73570029993/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((73570029993/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (325749905109/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((325749905109/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (712013/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((712013/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (397259434021/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((397259434021/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (427805802481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((427805802481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (820426993367/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((820426993367/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (712013/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((712013/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (799376003963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((799376003963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (865699/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((865699/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (866309049803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((866309049803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (39996162547/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((39996162547/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (712013/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((712013/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (48931137913/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((48931137913/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (145832173753/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((145832173753/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (344629/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((344629/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (315238738199/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((315238738199/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (249302395169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((249302395169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (145832173753/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((145832173753/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (423157/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((423157/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (393868060021/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((393868060021/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (484401076477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((484401076477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (99646733323/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((99646733323/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (654075213713/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((654075213713/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (143980386533/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-143980386533/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (116419170937/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-116419170937/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (5183205029/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-5183205029/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (76843/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-76843/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (24596238903/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-24596238903/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (64515611883/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-64515611883/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (99944351843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-99944351843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (93823057643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-93823057643/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (26801241861/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-26801241861/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(-1,[27, 479]), (-1,[47, 279]), (1,[79, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 3 6 8
def clause : Clause := [[(-1,[36, 578]), (1,[368, 57]), (-1,[68, 357]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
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
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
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
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 7 3 4 8 9
def clause : Clause := [[(-1,[348, 79]), (-1,[489, 37]), (-1,[389, 47]), (1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (1,[35, 237]), (-1,[37, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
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
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 81, 71], ⟨368, false, (62521/200000)⟩⟩, ⟨.polynomial 1, [15, 61, 43], ⟨247, false, (453939/1000000)⟩⟩, ⟨.polynomial 2, [85, 73, 83, 77, 22], ⟨56, true, (204011/1000000)⟩⟩, ⟨.polynomial 3, [68, 56, 66, 64, 13], ⟨246, true, (7943/62500)⟩⟩, ⟨.polynomial 4, [87, 53, 84, 55, 27], ⟨358, true, (27273/200000)⟩⟩, ⟨.polynomial 5, [87, 0, 85, 53, 27], ⟨138, true, (236851/1000000)⟩⟩, ⟨.polynomial 6, [74, 55, 72, 56, 11], ⟨234, true, (22763/200000)⟩⟩, ⟨.polynomial 7, [98, 46, 84, 71, 25], ⟨247, true, (32821/250000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (32821/250000)⟩, ⟨234, true, (22763/200000)⟩, ⟨138, true, (236851/1000000)⟩, ⟨358, true, (27273/200000)⟩, ⟨246, true, (7943/62500)⟩, ⟨56, true, (204011/1000000)⟩, ⟨247, false, (453939/1000000)⟩, ⟨368, false, (62521/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 42, 84, 57, 15], ⟨48, true, (164443/1000000)⟩⟩, ⟨.polynomial 9, [2, 43, 72, 58, 16], ⟨248, true, (303/2500)⟩⟩, ⟨.polynomial 10, [72, 56, 70, 58, 25], ⟨157, true, (127433/1000000)⟩⟩, ⟨.polynomial 11, [100, 48, 84, 75, 29], ⟨129, true, (26547/250000)⟩⟩, ⟨.polynomial 12, [94, 50, 91, 6, 20], ⟨18, true, (16821/100000)⟩⟩, ⟨.polynomial 13, [95, 46, 86, 61, 17], ⟨15, true, (2126/15625)⟩⟩, ⟨.polynomial 13, [96, 47, 87, 62, 31], ⟨139, true, (34321/250000)⟩⟩, ⟨.polynomial 14, [102, 50, 92, 67, 13], ⟨79, true, (114319/1000000)⟩⟩]
def state1 : List Endpoint := [⟨79, true, (114319/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨15, true, (2126/15625)⟩, ⟨18, true, (16821/100000)⟩, ⟨129, true, (26547/250000)⟩, ⟨157, true, (127433/1000000)⟩, ⟨248, true, (303/2500)⟩, ⟨48, true, (164443/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [79, 49, 4, 56, 26], ⟨149, true, (104517/1000000)⟩⟩, ⟨.polynomial 16, [0, 109, 5, 101, 80, 99, 30], ⟨39, true, (35091/125000)⟩⟩, ⟨.polynomial 17, [8, 0, 52, 110, 81, 98, 41], ⟨289, true, (321931/1000000)⟩⟩, ⟨.polynomial 18, [88, 96, 65, 110, 79, 103, 38], ⟨237, true, (137667/1000000)⟩⟩, ⟨.polynomial 19, [67, 97, 52, 104, 66, 98, 39], ⟨367, true, (110231/1000000)⟩⟩, ⟨.polynomial 20, [85, 92, 59, 109, 11, 95, 30], ⟨46, true, (124033/1000000)⟩⟩, ⟨.polynomial 21, [5, 110, 10, 0, 85, 96, 35], ⟨69, true, (4037/40000)⟩⟩, ⟨.polynomial 22, [73, 94, 61, 104, 72, 97, 28], ⟨46, true, (127091/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (127091/1000000)⟩, ⟨69, true, (4037/40000)⟩, ⟨46, true, (124033/1000000)⟩, ⟨367, true, (110231/1000000)⟩, ⟨237, true, (137667/1000000)⟩, ⟨289, true, (321931/1000000)⟩, ⟨39, true, (35091/125000)⟩, ⟨149, true, (104517/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [14, 8, 58, 111, 5, 101, 36], ⟨78, true, (70253/500000)⟩⟩, ⟨.polynomial 24, [86, 95, 78, 100, 83, 96, 49], ⟨569, true, (179863/1000000)⟩⟩, ⟨.polynomial 25, [83, 1, 81, 13, 82, 97, 50], ⟨167, true, (22567/200000)⟩⟩, ⟨.polynomial 26, [82, 97, 79, 98, 80, 2, 51], ⟨679, true, (65043/500000)⟩⟩, ⟨.polynomial 27, [73, 91, 56, 21, 13, 24, 41], ⟨369, true, (5343/50000)⟩⟩, ⟨.polynomial 28, [110, 88, 100, 98, 109, 90, 55], ⟨368, true, (119009/1000000)⟩⟩, ⟨.polynomial 29, [109, 90, 69, 120, 107, 92, 44], ⟨17, true, (138283/1000000)⟩⟩, ⟨.polynomial 30, [118, 14, 83, 110, 116, 70, 44], ⟨79, true, (67511/500000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (67511/500000)⟩, ⟨17, true, (138283/1000000)⟩, ⟨368, true, (119009/1000000)⟩, ⟨369, true, (5343/50000)⟩, ⟨679, true, (65043/500000)⟩, ⟨167, true, (22567/200000)⟩, ⟨569, true, (179863/1000000)⟩, ⟨78, true, (70253/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨79, true, (67511/500000)⟩, ⟨17, true, (138283/1000000)⟩, ⟨368, true, (119009/1000000)⟩, ⟨369, true, (5343/50000)⟩, ⟨679, true, (65043/500000)⟩, ⟨167, true, (22567/200000)⟩, ⟨569, true, (179863/1000000)⟩, ⟨46, true, (127091/1000000)⟩, ⟨69, true, (4037/40000)⟩, ⟨367, true, (110231/1000000)⟩, ⟨237, true, (137667/1000000)⟩, ⟨149, true, (104517/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨15, true, (2126/15625)⟩, ⟨157, true, (127433/1000000)⟩, ⟨248, true, (303/2500)⟩, ⟨48, true, (164443/1000000)⟩, ⟨247, true, (32821/250000)⟩, ⟨138, true, (236851/1000000)⟩, ⟨358, true, (27273/200000)⟩, ⟨246, true, (7943/62500)⟩, ⟨56, true, (204011/1000000)⟩, ⟨368, false, (62521/200000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨158, false, (8802087307/12500000000)⟩, ⟨489, false, (548785546231/1000000000000)⟩, ⟨148, false, (303264903639/500000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨13, false, (145832173753/250000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨27, false, (99646733323/200000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (64515611883/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 15, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 89, 92, 93, 95, 96, 98, 99, 102, 103, 104, 105, 106, 109, 112, 113, 114, 115, 118, 120, 121, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [88, 56, 19, 84, 85, 60, 37], ⟨347, true, (6589/50000)⟩⟩, ⟨.polynomial 32, [87, 51, 81, 65, 86, 53, 23], ⟨57, true, (138337/1000000)⟩⟩, ⟨.polynomial 33, [67, 82, 15, 4, 89, 53, 45], ⟨168, true, (7003/40000)⟩⟩, ⟨.polynomial 34, [68, 51, 56, 65, 15, 53, 31], ⟨178, true, (106109/1000000)⟩⟩, ⟨.polynomial 35, [92, 52, 23, 4, 89, 53, 41], ⟨379, true, (1391/10000)⟩⟩, ⟨.polynomial 36, [95, 12, 25], ⟨24, true, (347179/1000000)⟩⟩, ⟨.polynomial 37, [49, 4, 70], ⟨37, false, (614977/1000000)⟩⟩, ⟨.polynomial 38, [93, 88, 16], ⟨37, true, (296231/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (296231/1000000)⟩, ⟨37, false, (614977/1000000)⟩, ⟨24, true, (347179/1000000)⟩, ⟨379, true, (1391/10000)⟩, ⟨178, true, (106109/1000000)⟩, ⟨168, true, (7003/40000)⟩, ⟨57, true, (138337/1000000)⟩, ⟨347, true, (6589/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [94, 88, 10], ⟨38, true, (305009/1000000)⟩⟩, ⟨.polynomial 40, [95, 17, 12], ⟨39, true, (60157/200000)⟩⟩, ⟨.polynomial 41, [94, 11, 67], ⟨14, true, (324283/1000000)⟩⟩, ⟨.polynomial 42, [95, 11, 66], ⟨49, true, (160511/500000)⟩⟩, ⟨.polynomial 43, [22, 85, 76], ⟨235, true, (323667/1000000)⟩⟩, ⟨.polynomial 44, [91, 82, 16], ⟨239, true, (14643/50000)⟩⟩, ⟨.polynomial 45, [31, 87, 74], ⟨245, true, (79321/250000)⟩⟩, ⟨.polynomial 46, [89, 84, 21], ⟨259, true, (365863/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (365863/1000000)⟩, ⟨245, true, (79321/250000)⟩, ⟨239, true, (14643/50000)⟩, ⟨235, true, (323667/1000000)⟩, ⟨49, true, (160511/500000)⟩, ⟨14, true, (324283/1000000)⟩, ⟨39, true, (60157/200000)⟩, ⟨38, true, (305009/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [88, 87, 21], ⟨127, true, (59767/200000)⟩⟩, ⟨.polynomial 48, [89, 87, 14], ⟨128, true, (14443/40000)⟩⟩, ⟨.polynomial 49, [89, 87, 22], ⟨279, true, (158043/500000)⟩⟩, ⟨.polynomial 50, [83, 28, 71], ⟨356, true, (296231/1000000)⟩⟩, ⟨.polynomial 51, [77, 76, 16], ⟨148, true, (292109/1000000)⟩⟩, ⟨.polynomial 52, [35, 71, 17], ⟨158, true, (163271/500000)⟩⟩, ⟨.polynomial 53, [3, 68], ⟨79, true, (81071/500000)⟩⟩, ⟨.polynomial 54, [14, 16], ⟨378, true, (30413/250000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (30413/250000)⟩, ⟨79, true, (81071/500000)⟩, ⟨158, true, (163271/500000)⟩, ⟨148, true, (292109/1000000)⟩, ⟨356, true, (296231/1000000)⟩, ⟨279, true, (158043/500000)⟩, ⟨128, true, (14443/40000)⟩, ⟨127, true, (59767/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [11, 60], ⟨234, true, (30299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [71, 96, 106, 115, 16, 102, 1], ⟨368, true, (137921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 96, 106, 116, 15, 102, 5], ⟨146, true, (93861/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 97, 107, 117, 15, 102, 81], ⟨469, true, (366743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 98, 108, 118, 29, 11, 24], ⟨167, true, (149287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [74, 99, 109, 119, 6, 10, 77], ⟨679, true, (9319/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 10, 51, 116, 112, 42, 83], ⟨169, true, (4147/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 95, 29, 23, 47, 97, 90], ⟨478, true, (2017/20000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (2017/20000)⟩, ⟨169, true, (4147/40000)⟩, ⟨679, true, (9319/62500)⟩, ⟨167, true, (149287/1000000)⟩, ⟨469, true, (366743/1000000)⟩, ⟨146, true, (93861/250000)⟩, ⟨368, true, (137921/1000000)⟩, ⟨234, true, (30299/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 95, 115, 118, 48, 98, 11], ⟨468, true, (68067/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 7, 113, 119, 76, 52], ⟨356, false, (50517/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 8, 114, 120, 118, 33, 2], ⟨467, true, (101697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [76, 9, 115, 121, 48, 100, 13], ⟨156, true, (127393/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [76, 96, 34, 120, 116, 3, 87], ⟨678, true, (1299/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [76, 94, 38, 121, 31, 113], ⟨247, true, (140483/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [77, 95, 39, 122, 129, 73], ⟨127, false, (619983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [78, 96, 40, 123, 128, 54, 21], ⟨278, true, (174857/1000000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (174857/1000000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨247, true, (140483/1000000)⟩, ⟨678, true, (1299/10000)⟩, ⟨156, true, (127393/500000)⟩, ⟨467, true, (101697/1000000)⟩, ⟨356, false, (50517/100000)⟩, ⟨468, true, (68067/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨278, true, (174857/1000000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨247, true, (140483/1000000)⟩, ⟨678, true, (1299/10000)⟩, ⟨156, true, (127393/500000)⟩, ⟨467, true, (101697/1000000)⟩, ⟨356, false, (50517/100000)⟩, ⟨169, true, (4147/40000)⟩, ⟨679, true, (9319/62500)⟩, ⟨167, true, (149287/1000000)⟩, ⟨469, true, (366743/1000000)⟩, ⟨146, true, (93861/250000)⟩, ⟨368, true, (137921/1000000)⟩, ⟨234, true, (30299/250000)⟩, ⟨356, true, (296231/1000000)⟩, ⟨279, true, (158043/500000)⟩, ⟨127, true, (59767/200000)⟩, ⟨259, true, (365863/1000000)⟩, ⟨245, true, (79321/250000)⟩, ⟨239, true, (14643/50000)⟩, ⟨235, true, (323667/1000000)⟩, ⟨14, true, (324283/1000000)⟩, ⟨39, true, (60157/200000)⟩, ⟨38, true, (305009/1000000)⟩, ⟨379, true, (1391/10000)⟩, ⟨178, true, (106109/1000000)⟩, ⟨168, true, (7003/40000)⟩, ⟨347, true, (6589/50000)⟩, ⟨17, true, (138283/1000000)⟩, ⟨369, true, (5343/50000)⟩, ⟨46, true, (127091/1000000)⟩, ⟨367, true, (110231/1000000)⟩, ⟨149, true, (104517/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨138, true, (236851/1000000)⟩, ⟨246, true, (7943/62500)⟩, ⟨56, true, (204011/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨158, false, (8802087307/12500000000)⟩, ⟨489, false, (548785546231/1000000000000)⟩, ⟨148, false, (303264903639/500000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨13, false, (145832173753/250000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨27, false, (99646733323/200000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (64515611883/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 35, 36, 37, 39, 41, 43, 47, 49, 51, 52, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 124, 126, 128, 130, 131, 132] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [53, 68, 28, 90, 23, 76, 34], ⟨378, true, (28203/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 12, 82, 36, 18, 70, 66], ⟨569, true, (105627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 70, 18, 4, 19, 71, 67], ⟨579, true, (30573/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 13, 82, 38, 97, 24, 92], ⟨16, true, (58923/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 71, 19, 6, 98, 25, 93], ⟨17, true, (88723/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [51, 3, 84, 88, 23, 89], ⟨246, true, (132089/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 15, 86, 87, 19, 83, 33], ⟨346, true, (182353/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [13, 71, 38, 81, 49, 36], ⟨379, false, (430183/1000000)⟩⟩]
def state9 : List Endpoint := [⟨379, false, (430183/1000000)⟩, ⟨346, true, (182353/1000000)⟩, ⟨246, true, (132089/1000000)⟩, ⟨17, true, (88723/500000)⟩, ⟨16, true, (58923/500000)⟩, ⟨579, true, (30573/250000)⟩, ⟨569, true, (105627/500000)⟩, ⟨378, true, (28203/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 72, 39, 82, 83, 12], ⟨157, true, (77033/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [15, 73, 40, 83, 42, 74, 16], ⟨179, true, (103117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [52, 7, 34, 84, 86, 80, 76], ⟨478, true, (58647/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [50, 73, 78, 0, 22, 37, 18], ⟨167, true, (16183/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 37, 75, 3, 48, 8, 100], ⟨67, true, (113009/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 75, 10, 76, 105, 36, 35], ⟨37, true, (182959/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [51, 76, 11, 77, 34, 99, 33], ⟨237, true, (163321/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 77, 12, 78, 29, 27, 44], ⟨367, true, (72231/500000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (72231/500000)⟩, ⟨237, true, (163321/1000000)⟩, ⟨37, true, (182959/500000)⟩, ⟨67, true, (113009/1000000)⟩, ⟨167, true, (16183/100000)⟩, ⟨478, true, (58647/500000)⟩, ⟨179, true, (103117/1000000)⟩, ⟨157, true, (77033/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [108, 71], ⟨58, true, (425861/1000000)⟩⟩, ⟨.polynomial 57, [4, 81], ⟨35, true, (712859/1000000)⟩⟩, ⟨.polynomial 58, [98, 23], ⟨124, true, (701547/1000000)⟩⟩, ⟨.polynomial 59, [99, 24], ⟨249, true, (701547/1000000)⟩⟩, ⟨.polynomial 60, [113, 50, 14], ⟨24, true, (17609/50000)⟩⟩, ⟨.polynomial 61, [112, 51, 14], ⟨34, true, (100611/250000)⟩⟩, ⟨.polynomial 62, [113, 18, 95], ⟨13, true, (151923/500000)⟩⟩, ⟨.polynomial 0, [114, 111, 35], ⟨38, true, (323921/1000000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (323921/1000000)⟩, ⟨13, true, (151923/500000)⟩, ⟨34, true, (100611/250000)⟩, ⟨24, true, (17609/50000)⟩, ⟨249, true, (701547/1000000)⟩, ⟨124, true, (701547/1000000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨58, true, (425861/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨38, true, (323921/1000000)⟩, ⟨13, true, (151923/500000)⟩, ⟨34, true, (100611/250000)⟩, ⟨24, true, (17609/50000)⟩, ⟨249, true, (701547/1000000)⟩, ⟨124, true, (701547/1000000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨58, true, (425861/1000000)⟩, ⟨367, true, (72231/500000)⟩, ⟨237, true, (163321/1000000)⟩, ⟨37, true, (182959/500000)⟩, ⟨67, true, (113009/1000000)⟩, ⟨167, true, (16183/100000)⟩, ⟨478, true, (58647/500000)⟩, ⟨179, true, (103117/1000000)⟩, ⟨379, false, (430183/1000000)⟩, ⟨17, true, (88723/500000)⟩, ⟨16, true, (58923/500000)⟩, ⟨579, true, (30573/250000)⟩, ⟨569, true, (105627/500000)⟩, ⟨378, true, (28203/200000)⟩, ⟨278, true, (174857/1000000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨247, true, (140483/1000000)⟩, ⟨678, true, (1299/10000)⟩, ⟨356, false, (50517/100000)⟩, ⟨169, true, (4147/40000)⟩, ⟨679, true, (9319/62500)⟩, ⟨234, true, (30299/250000)⟩, ⟨239, true, (14643/50000)⟩, ⟨178, true, (106109/1000000)⟩, ⟨149, true, (104517/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨148, false, (303264903639/500000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨13, false, (145832173753/250000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨27, false, (99646733323/200000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (64515611883/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 37, 43, 49, 56, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [81, 16, 60], ⟨14, true, (181723/500000)⟩⟩, ⟨.polynomial 64, [10, 75, 67], ⟨235, true, (349321/1000000)⟩⟩, ⟨.polynomial 1, [25, 76, 65], ⟨245, true, (326483/1000000)⟩⟩, ⟨.polynomial 65, [77, 24, 59], ⟨258, true, (360857/1000000)⟩⟩, ⟨.polynomial 66, [79, 75, 23], ⟨259, true, (198627/500000)⟩⟩, ⟨.polynomial 67, [78, 77, 17], ⟨127, true, (34783/100000)⟩⟩, ⟨.polynomial 68, [78, 77, 33], ⟨279, true, (5236/15625)⟩⟩, ⟨.polynomial 69, [73, 15, 64], ⟨356, true, (165231/500000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (165231/500000)⟩, ⟨279, true, (5236/15625)⟩, ⟨127, true, (34783/100000)⟩, ⟨259, true, (198627/500000)⟩, ⟨258, true, (360857/1000000)⟩, ⟨245, true, (326483/1000000)⟩, ⟨235, true, (349321/1000000)⟩, ⟨14, true, (181723/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [68, 21, 38], ⟨148, true, (316403/1000000)⟩⟩, ⟨.polynomial 71, [22, 68, 64], ⟨489, true, (151647/500000)⟩⟩, ⟨.polynomial 72, [67, 66, 34], ⟨568, true, (3159/10000)⟩⟩, ⟨.polynomial 73, [67, 29, 66], ⟨589, true, (77073/250000)⟩⟩, ⟨.polynomial 2, [18, 91, 94, 19, 60], ⟨56, true, (106197/500000)⟩⟩, ⟨.polynomial 3, [10, 84, 17, 88, 52], ⟨246, true, (33569/250000)⟩⟩, ⟨.polynomial 4, [20, 82, 14, 84, 65], ⟨358, true, (36839/250000)⟩⟩, ⟨.polynomial 5, [16, 0, 15, 82, 65], ⟨138, true, (275697/1000000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (275697/1000000)⟩, ⟨358, true, (36839/250000)⟩, ⟨246, true, (33569/250000)⟩, ⟨56, true, (106197/500000)⟩, ⟨589, true, (77073/250000)⟩, ⟨568, true, (3159/10000)⟩, ⟨489, true, (151647/500000)⟩, ⟨148, true, (316403/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [19, 76, 97, 21, 62], ⟨247, true, (4443/31250)⟩⟩, ⟨.polynomial 9, [45, 7, 21, 85, 53], ⟨248, true, (128381/1000000)⟩⟩, ⟨.polynomial 74, [24, 75, 5, 84, 43], ⟨57, true, (34067/200000)⟩⟩, ⟨.polynomial 11, [103, 50, 99, 24, 65], ⟨129, true, (2719/25000)⟩⟩, ⟨.polynomial 13, [21, 78, 100, 87, 65], ⟨139, true, (28249/200000)⟩⟩, ⟨.polynomial 15, [25, 79, 1, 82, 60], ⟨149, true, (52919/500000)⟩⟩, ⟨.polynomial 75, [97, 22, 11, 107, 18, 104, 72], ⟨268, true, (54981/500000)⟩⟩, ⟨.polynomial 20, [28, 102, 14, 106, 5, 40, 61], ⟨46, true, (13383/100000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (13383/100000)⟩, ⟨268, true, (54981/500000)⟩, ⟨149, true, (52919/500000)⟩, ⟨139, true, (28249/200000)⟩, ⟨129, true, (2719/25000)⟩, ⟨57, true, (34067/200000)⟩, ⟨248, true, (128381/1000000)⟩, ⟨247, true, (4443/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [2, 107, 4, 0, 28, 41, 66], ⟨69, true, (30899/250000)⟩⟩, ⟨.polynomial 22, [94, 104, 16, 107, 93, 42, 59], ⟨46, true, (16997/125000)⟩⟩, ⟨.polynomial 76, [17, 36, 10, 107, 94, 42, 63], ⟨78, true, (184569/1000000)⟩⟩, ⟨.polynomial 26, [99, 105, 20, 106, 98, 0, 79], ⟨679, true, (149317/1000000)⟩⟩, ⟨.polynomial 27, [93, 32, 54, 56, 7, 14, 70], ⟨369, true, (111709/1000000)⟩⟩, ⟨.polynomial 28, [111, 25, 108, 27, 29, 104, 83], ⟨368, true, (147033/1000000)⟩⟩, ⟨.polynomial 31, [36, 43, 15, 111, 30, 93, 74], ⟨347, true, (162783/1000000)⟩⟩, ⟨.polynomial 77, [59, 86, 35, 51, 60, 44, 67], ⟨278, true, (90967/500000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (90967/500000)⟩, ⟨347, true, (162783/1000000)⟩, ⟨368, true, (147033/1000000)⟩, ⟨369, true, (111709/1000000)⟩, ⟨679, true, (149317/1000000)⟩, ⟨78, true, (184569/1000000)⟩, ⟨46, true, (16997/125000)⟩, ⟨69, true, (30899/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [99, 87, 90, 52, 11, 88, 67], ⟨178, true, (56449/500000)⟩⟩, ⟨.polynomial 78, [36, 47, 32, 26, 117, 92, 75], ⟨79, true, (192491/1000000)⟩⟩, ⟨.polynomial 79, [36, 89, 102, 0, 34, 93, 49], ⟨48, true, (49661/250000)⟩⟩, ⟨.polynomial 35, [41, 90, 20, 1, 35, 53, 79], ⟨379, true, (42877/250000)⟩⟩, ⟨.polynomial 36, [119, 10, 22], ⟨24, true, (90813/250000)⟩⟩, ⟨.polynomial 80, [120, 116, 14], ⟨28, true, (147981/500000)⟩⟩, ⟨.polynomial 37, [88, 19, 104], ⟨37, false, (582979/1000000)⟩⟩, ⟨.polynomial 39, [121, 118, 9], ⟨38, true, (333033/1000000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (333033/1000000)⟩, ⟨37, false, (582979/1000000)⟩, ⟨28, true, (147981/500000)⟩, ⟨24, true, (90813/250000)⟩, ⟨379, true, (42877/250000)⟩, ⟨48, true, (49661/250000)⟩, ⟨79, true, (192491/1000000)⟩, ⟨178, true, (56449/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [122, 15, 11], ⟨39, true, (65661/200000)⟩⟩, ⟨.polynomial 42, [122, 7, 100], ⟨49, true, (378491/1000000)⟩⟩, ⟨.polynomial 81, [23, 15, 98], ⟨58, true, (13997/31250)⟩⟩, ⟨.polynomial 44, [120, 114, 14], ⟨239, true, (297709/1000000)⟩⟩, ⟨.polynomial 45, [27, 118, 107], ⟨245, true, (20511/62500)⟩⟩, ⟨.polynomial 82, [119, 13, 101], ⟨258, true, (183967/500000)⟩⟩, ⟨.polynomial 49, [118, 117, 18], ⟨279, true, (335317/1000000)⟩⟩, ⟨.polynomial 51, [107, 60, 14], ⟨148, true, (40399/125000)⟩⟩]
def state17 : List Endpoint := [⟨148, true, (40399/125000)⟩, ⟨279, true, (335317/1000000)⟩, ⟨258, true, (183967/500000)⟩, ⟨245, true, (20511/62500)⟩, ⟨239, true, (297709/1000000)⟩, ⟨58, true, (13997/31250)⟩, ⟨49, true, (378491/1000000)⟩, ⟨39, true, (65661/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨148, true, (40399/125000)⟩, ⟨279, true, (335317/1000000)⟩, ⟨258, true, (183967/500000)⟩, ⟨245, true, (20511/62500)⟩, ⟨239, true, (297709/1000000)⟩, ⟨58, true, (13997/31250)⟩, ⟨49, true, (378491/1000000)⟩, ⟨39, true, (65661/200000)⟩, ⟨38, true, (333033/1000000)⟩, ⟨37, false, (582979/1000000)⟩, ⟨28, true, (147981/500000)⟩, ⟨24, true, (90813/250000)⟩, ⟨379, true, (42877/250000)⟩, ⟨48, true, (49661/250000)⟩, ⟨79, true, (192491/1000000)⟩, ⟨178, true, (56449/500000)⟩, ⟨347, true, (162783/1000000)⟩, ⟨369, true, (111709/1000000)⟩, ⟨46, true, (16997/125000)⟩, ⟨69, true, (30899/250000)⟩, ⟨268, true, (54981/500000)⟩, ⟨149, true, (52919/500000)⟩, ⟨139, true, (28249/200000)⟩, ⟨129, true, (2719/25000)⟩, ⟨57, true, (34067/200000)⟩, ⟨248, true, (128381/1000000)⟩, ⟨138, true, (275697/1000000)⟩, ⟨358, true, (36839/250000)⟩, ⟨246, true, (33569/250000)⟩, ⟨56, true, (106197/500000)⟩, ⟨589, true, (77073/250000)⟩, ⟨568, true, (3159/10000)⟩, ⟨489, true, (151647/500000)⟩, ⟨356, true, (165231/500000)⟩, ⟨127, true, (34783/100000)⟩, ⟨259, true, (198627/500000)⟩, ⟨235, true, (349321/1000000)⟩, ⟨14, true, (181723/500000)⟩, ⟨249, true, (701547/1000000)⟩, ⟨124, true, (701547/1000000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨367, true, (72231/500000)⟩, ⟨37, true, (182959/500000)⟩, ⟨67, true, (113009/1000000)⟩, ⟨478, true, (58647/500000)⟩, ⟨17, true, (88723/500000)⟩, ⟨16, true, (58923/500000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨148, false, (303264903639/500000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨13, false, (145832173753/250000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨27, false, (99646733323/200000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 46, 47, 52, 53, 54, 56, 58, 59, 61, 64, 65, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [8, 9], ⟨378, true, (71623/500000)⟩⟩, ⟨.polynomial 83, [43, 65], ⟨78, true, (187571/1000000)⟩⟩, ⟨.polynomial 55, [38, 61], ⟨234, true, (65401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [72, 91, 46, 101, 11, 95, 2], ⟨368, true, (147183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 24, 98, 102, 41, 43, 4], ⟨146, true, (40497/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [73, 25, 99, 103, 11, 43, 37], ⟨469, true, (49603/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 26, 100, 104, 51, 40, 21], ⟨167, true, (34531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [75, 27, 101, 105, 21, 8, 78], ⟨679, true, (162107/1000000)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (162107/1000000)⟩, ⟨167, true, (34531/200000)⟩, ⟨469, true, (49603/125000)⟩, ⟨146, true, (40497/100000)⟩, ⟨368, true, (147183/1000000)⟩, ⟨234, true, (65401/500000)⟩, ⟨78, true, (187571/1000000)⟩, ⟨378, true, (71623/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 41, 37, 105, 103, 30, 82], ⟨169, true, (105107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 90, 55, 106, 22, 93, 9], ⟨468, true, (73271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [74, 6, 104, 107, 50, 15], ⟨56, true, (108253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [75, 7, 105, 108, 77, 38], ⟨356, false, (6289/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [76, 8, 106, 109, 108, 28, 56], ⟨467, true, (110547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [76, 92, 37, 109, 23, 38, 15], ⟨278, true, (47109/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [77, 93, 38, 110, 108, 4, 45], ⟨678, true, (17543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [77, 91, 60, 111, 26, 54], ⟨247, true, (14367/100000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (14367/100000)⟩, ⟨678, true, (17543/125000)⟩, ⟨278, true, (47109/250000)⟩, ⟨467, true, (110547/1000000)⟩, ⟨356, false, (6289/12500)⟩, ⟨56, true, (108253/500000)⟩, ⟨468, true, (73271/500000)⟩, ⟨169, true, (105107/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [78, 92, 61, 112, 24, 100, 42], ⟨378, true, (150037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [75, 12, 106, 45, 52, 94, 91], ⟨569, true, (58807/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 94, 52, 2, 53, 95, 92], ⟨579, true, (62831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [76, 13, 106, 47, 118, 56, 114], ⟨16, true, (122053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [77, 95, 21, 4, 119, 57, 115], ⟨17, true, (197753/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [76, 3, 108, 112, 24, 59], ⟨246, true, (134497/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [77, 4, 109, 113, 80, 102, 43], ⟨146, false, (151843/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [70, 16, 111, 112, 48, 23, 67], ⟨468, true, (151267/1000000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (151267/1000000)⟩, ⟨146, false, (151843/250000)⟩, ⟨246, true, (134497/1000000)⟩, ⟨17, true, (197753/1000000)⟩, ⟨16, true, (122053/1000000)⟩, ⟨579, true, (62831/500000)⟩, ⟨569, true, (58807/250000)⟩, ⟨378, true, (150037/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨468, true, (151267/1000000)⟩, ⟨146, false, (151843/250000)⟩, ⟨246, true, (134497/1000000)⟩, ⟨17, true, (197753/1000000)⟩, ⟨16, true, (122053/1000000)⟩, ⟨579, true, (62831/500000)⟩, ⟨569, true, (58807/250000)⟩, ⟨378, true, (150037/1000000)⟩, ⟨678, true, (17543/125000)⟩, ⟨278, true, (47109/250000)⟩, ⟨467, true, (110547/1000000)⟩, ⟨356, false, (6289/12500)⟩, ⟨56, true, (108253/500000)⟩, ⟨169, true, (105107/1000000)⟩, ⟨679, true, (162107/1000000)⟩, ⟨167, true, (34531/200000)⟩, ⟨368, true, (147183/1000000)⟩, ⟨234, true, (65401/500000)⟩, ⟨78, true, (187571/1000000)⟩, ⟨239, true, (297709/1000000)⟩, ⟨39, true, (65661/200000)⟩, ⟨38, true, (333033/1000000)⟩, ⟨379, true, (42877/250000)⟩, ⟨178, true, (56449/500000)⟩, ⟨369, true, (111709/1000000)⟩, ⟨46, true, (16997/125000)⟩, ⟨69, true, (30899/250000)⟩, ⟨149, true, (52919/500000)⟩, ⟨139, true, (28249/200000)⟩, ⟨129, true, (2719/25000)⟩, ⟨589, true, (77073/250000)⟩, ⟨489, true, (151647/500000)⟩, ⟨356, true, (165231/500000)⟩, ⟨235, true, (349321/1000000)⟩, ⟨124, true, (701547/1000000)⟩, ⟨35, true, (712859/1000000)⟩, ⟨367, true, (72231/500000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨148, false, (303264903639/500000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 28, 31, 32, 36, 39, 41, 42, 43, 45, 46, 47, 54, 56, 57, 60, 63, 64, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 61, 36, 70, 35, 12], ⟨57, true, (171789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 62, 37, 71, 22, 51, 82], ⟨78, false, (103679/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [13, 63, 38, 72, 30, 64, 15], ⟨179, true, (20831/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [44, 8, 25, 73, 75, 69, 34], ⟨478, true, (120467/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 19, 14, 68, 38, 6], ⟨247, true, (148281/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [44, 28, 1, 69, 70, 67, 35], ⟨579, true, (126011/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [44, 65, 0, 66, 41, 27, 26], ⟨37, true, (392163/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [45, 66, 1, 67, 19, 88, 33], ⟨67, true, (11817/100000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (11817/100000)⟩, ⟨37, true, (392163/1000000)⟩, ⟨579, true, (126011/1000000)⟩, ⟨247, true, (148281/1000000)⟩, ⟨478, true, (120467/1000000)⟩, ⟨179, true, (20831/200000)⟩, ⟨78, false, (103679/250000)⟩, ⟨57, true, (171789/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [46, 67, 2, 68, 41, 87, 27], ⟨237, true, (168303/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 68, 3, 69, 41, 25, 33], ⟨367, true, (15529/100000)⟩⟩, ⟨.polynomial 57, [2, 71], ⟨35, true, (35901/50000)⟩⟩, ⟨.polynomial 58, [87, 21], ⟨124, true, (710397/1000000)⟩⟩, ⟨.polynomial 59, [88, 22], ⟨249, true, (710397/1000000)⟩⟩, ⟨.polynomial 60, [98, 38, 15], ⟨24, true, (363473/1000000)⟩⟩, ⟨.polynomial 84, [99, 6, 90], ⟨27, true, (30417/100000)⟩⟩, ⟨.polynomial 85, [70, 8, 85], ⟨57, false, (361151/1000000)⟩⟩]
def state22 : List Endpoint := [⟨57, false, (361151/1000000)⟩, ⟨27, true, (30417/100000)⟩, ⟨24, true, (363473/1000000)⟩, ⟨249, true, (710397/1000000)⟩, ⟨124, true, (710397/1000000)⟩, ⟨35, true, (35901/50000)⟩, ⟨367, true, (15529/100000)⟩, ⟨237, true, (168303/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [100, 20, 85], ⟨13, true, (308053/1000000)⟩⟩, ⟨.polynomial 0, [101, 98, 33], ⟨38, true, (333183/1000000)⟩⟩, ⟨.polynomial 63, [101, 21, 82], ⟨14, true, (383753/1000000)⟩⟩, ⟨.polynomial 86, [18, 37, 79], ⟨58, true, (11309/25000)⟩⟩, ⟨.polynomial 64, [11, 97, 90], ⟨235, true, (354303/1000000)⟩⟩, ⟨.polynomial 1, [16, 98, 88], ⟨245, true, (334281/1000000)⟩⟩, ⟨.polynomial 65, [99, 31, 82], ⟨258, true, (93609/250000)⟩⟩, ⟨.polynomial 66, [101, 98, 29], ⟨259, true, (105307/250000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (105307/250000)⟩, ⟨258, true, (93609/250000)⟩, ⟨245, true, (334281/1000000)⟩, ⟨235, true, (354303/1000000)⟩, ⟨58, true, (11309/25000)⟩, ⟨14, true, (383753/1000000)⟩, ⟨38, true, (333183/1000000)⟩, ⟨13, true, (308053/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [100, 99, 38], ⟨279, true, (348107/1000000)⟩⟩, ⟨.polynomial 69, [95, 15, 86], ⟨356, true, (34129/100000)⟩⟩, ⟨.polynomial 70, [90, 22, 49], ⟨148, true, (65273/200000)⟩⟩, ⟨.polynomial 71, [23, 90, 86], ⟨489, true, (306467/1000000)⟩⟩, ⟨.polynomial 72, [89, 88, 36], ⟨568, true, (40793/125000)⟩⟩, ⟨.polynomial 2, [18, 110, 113, 9, 83], ⟨56, true, (218299/1000000)⟩⟩, ⟨.polynomial 3, [8, 105, 17, 108, 75], ⟨246, true, (136451/1000000)⟩⟩, ⟨.polynomial 87, [19, 106, 0, 60, 78], ⟨126, true, (46729/500000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (46729/500000)⟩, ⟨246, true, (136451/1000000)⟩, ⟨56, true, (218299/1000000)⟩, ⟨568, true, (40793/125000)⟩, ⟨489, true, (306467/1000000)⟩, ⟨148, true, (65273/200000)⟩, ⟨356, true, (34129/100000)⟩, ⟨279, true, (348107/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨126, true, (46729/500000)⟩, ⟨246, true, (136451/1000000)⟩, ⟨56, true, (218299/1000000)⟩, ⟨568, true, (40793/125000)⟩, ⟨489, true, (306467/1000000)⟩, ⟨148, true, (65273/200000)⟩, ⟨356, true, (34129/100000)⟩, ⟨279, true, (348107/1000000)⟩, ⟨259, true, (105307/250000)⟩, ⟨258, true, (93609/250000)⟩, ⟨235, true, (354303/1000000)⟩, ⟨14, true, (383753/1000000)⟩, ⟨38, true, (333183/1000000)⟩, ⟨13, true, (308053/1000000)⟩, ⟨57, false, (361151/1000000)⟩, ⟨27, true, (30417/100000)⟩, ⟨24, true, (363473/1000000)⟩, ⟨249, true, (710397/1000000)⟩, ⟨124, true, (710397/1000000)⟩, ⟨35, true, (35901/50000)⟩, ⟨367, true, (15529/100000)⟩, ⟨37, true, (392163/1000000)⟩, ⟨579, true, (126011/1000000)⟩, ⟨478, true, (120467/1000000)⟩, ⟨179, true, (20831/200000)⟩, ⟨78, false, (103679/250000)⟩, ⟨468, true, (151267/1000000)⟩, ⟨146, false, (151843/250000)⟩, ⟨17, true, (197753/1000000)⟩, ⟨16, true, (122053/1000000)⟩, ⟨378, true, (150037/1000000)⟩, ⟨467, true, (110547/1000000)⟩, ⟨356, false, (6289/12500)⟩, ⟨169, true, (105107/1000000)⟩, ⟨167, true, (34531/200000)⟩, ⟨234, true, (65401/500000)⟩, ⟨239, true, (297709/1000000)⟩, ⟨149, true, (52919/500000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨25, false, (654075213713/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨345, true, (76843/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 35, 36, 39, 42, 43, 45, 47, 49, 51, 59, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 4, [19, 71, 12, 73, 56], ⟨358, true, (37443/250000)⟩⟩, ⟨.polynomial 5, [14, 0, 13, 71, 56], ⟨138, true, (283679/1000000)⟩⟩, ⟨.polynomial 9, [37, 6, 19, 73, 44], ⟨248, true, (133607/1000000)⟩⟩, ⟨.polynomial 88, [21, 34, 4, 66, 30], ⟨247, true, (150191/1000000)⟩⟩, ⟨.polynomial 89, [0, 41, 21, 67, 52], ⟨479, true, (94611/1000000)⟩⟩, ⟨.polynomial 74, [24, 66, 7, 74, 37], ⟨57, true, (6923/40000)⟩⟩, ⟨.polynomial 11, [90, 43, 86, 24, 58], ⟨129, true, (27533/250000)⟩⟩, ⟨.polynomial 13, [20, 69, 87, 77, 58], ⟨139, true, (35479/250000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (35479/250000)⟩, ⟨129, true, (27533/250000)⟩, ⟨57, true, (6923/40000)⟩, ⟨479, true, (94611/1000000)⟩, ⟨247, true, (150191/1000000)⟩, ⟨248, true, (133607/1000000)⟩, ⟨138, true, (283679/1000000)⟩, ⟨358, true, (37443/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 90, [23, 77, 29, 84, 22], ⟨237, true, (11207/62500)⟩⟩, ⟨.polynomial 15, [26, 71, 2, 73, 54], ⟨149, true, (107173/1000000)⟩⟩, ⟨.polynomial 75, [87, 22, 13, 95, 19, 92, 65], ⟨268, true, (5681/50000)⟩⟩, ⟨.polynomial 20, [29, 90, 16, 94, 8, 40, 55], ⟨46, true, (137399/1000000)⟩⟩, ⟨.polynomial 21, [2, 95, 5, 0, 29, 41, 60], ⟨69, true, (129059/1000000)⟩⟩, ⟨.polynomial 22, [85, 92, 18, 95, 84, 42, 53], ⟨46, true, (137999/1000000)⟩⟩, ⟨.polynomial 91, [79, 35, 13, 95, 85, 8, 39], ⟨345, true, (8017/50000)⟩⟩, ⟨.polynomial 76, [20, 36, 13, 96, 86, 43, 58], ⟨78, true, (40383/200000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (40383/200000)⟩, ⟨345, true, (8017/50000)⟩, ⟨46, true, (137999/1000000)⟩, ⟨69, true, (129059/1000000)⟩, ⟨46, true, (137399/1000000)⟩, ⟨268, true, (5681/50000)⟩, ⟨149, true, (107173/1000000)⟩, ⟨237, true, (11207/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [84, 33, 49, 51, 8, 17, 64], ⟨369, true, (22897/200000)⟩⟩, ⟨.polynomial 28, [99, 26, 96, 27, 29, 94, 75], ⟨368, true, (150989/1000000)⟩⟩, ⟨.polynomial 31, [37, 41, 17, 99, 30, 84, 68], ⟨347, true, (167853/1000000)⟩⟩, ⟨.polynomial 77, [54, 78, 36, 49, 55, 42, 61], ⟨278, true, (194601/1000000)⟩⟩, ⟨.polynomial 92, [38, 79, 10, 0, 13, 43, 67], ⟨178, true, (115733/1000000)⟩⟩, ⟨.polynomial 78, [37, 45, 32, 28, 105, 16, 69], ⟨79, true, (208059/1000000)⟩⟩, ⟨.polynomial 35, [41, 81, 21, 0, 34, 44, 72], ⟨379, true, (178723/1000000)⟩⟩, ⟨.polynomial 39, [105, 102, 5], ⟨38, true, (336989/1000000)⟩⟩]
def state27 : List Endpoint := [⟨38, true, (336989/1000000)⟩, ⟨379, true, (178723/1000000)⟩, ⟨79, true, (208059/1000000)⟩, ⟨178, true, (115733/1000000)⟩, ⟨278, true, (194601/1000000)⟩, ⟨347, true, (167853/1000000)⟩, ⟨368, true, (150989/1000000)⟩, ⟨369, true, (22897/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [106, 11, 7], ⟨39, true, (10517/31250)⟩⟩, ⟨.polynomial 42, [106, 3, 20], ⟨49, true, (39567/100000)⟩⟩, ⟨.polynomial 81, [20, 10, 86], ⟨58, true, (46799/100000)⟩⟩, ⟨.polynomial 43, [18, 103, 96], ⟨235, true, (5708/15625)⟩⟩, ⟨.polynomial 44, [106, 102, 11], ⟨239, true, (60097/200000)⟩⟩, ⟨.polynomial 45, [25, 105, 95], ⟨245, true, (336191/1000000)⟩⟩, ⟨.polynomial 82, [106, 10, 90], ⟨258, true, (380601/1000000)⟩⟩, ⟨.polynomial 47, [31, 106, 65], ⟨127, true, (359113/1000000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (359113/1000000)⟩, ⟨258, true, (380601/1000000)⟩, ⟨245, true, (336191/1000000)⟩, ⟨239, true, (60097/200000)⟩, ⟨235, true, (5708/15625)⟩, ⟨58, true, (46799/100000)⟩, ⟨49, true, (39567/100000)⟩, ⟨39, true, (10517/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [95, 55, 11], ⟨148, true, (823/2500)⟩⟩, ⟨.polynomial 93, [56, 28, 92], ⟨489, true, (154039/500000)⟩⟩, ⟨.polynomial 55, [6, 83], ⟨234, true, (13679/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 24, 114, 118, 46, 53, 2], ⟨146, true, (415181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 25, 115, 119, 10, 53, 2], ⟨469, true, (50733/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [94, 26, 116, 120, 65, 5, 16], ⟨167, true, (181697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [95, 27, 117, 121, 16, 45, 97], ⟨679, true, (33793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [94, 45, 41, 121, 15, 38], ⟨368, true, (76177/500000)⟩⟩]
def state29 : List Endpoint := [⟨368, true, (76177/500000)⟩, ⟨679, true, (33793/200000)⟩, ⟨167, true, (181697/1000000)⟩, ⟨469, true, (50733/125000)⟩, ⟨146, true, (415181/1000000)⟩, ⟨234, true, (13679/100000)⟩, ⟨489, true, (154039/500000)⟩, ⟨148, true, (823/2500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨368, true, (76177/500000)⟩, ⟨679, true, (33793/200000)⟩, ⟨167, true, (181697/1000000)⟩, ⟨469, true, (50733/125000)⟩, ⟨146, true, (415181/1000000)⟩, ⟨234, true, (13679/100000)⟩, ⟨489, true, (154039/500000)⟩, ⟨148, true, (823/2500)⟩, ⟨127, true, (359113/1000000)⟩, ⟨258, true, (380601/1000000)⟩, ⟨245, true, (336191/1000000)⟩, ⟨239, true, (60097/200000)⟩, ⟨58, true, (46799/100000)⟩, ⟨39, true, (10517/31250)⟩, ⟨38, true, (336989/1000000)⟩, ⟨379, true, (178723/1000000)⟩, ⟨79, true, (208059/1000000)⟩, ⟨178, true, (115733/1000000)⟩, ⟨347, true, (167853/1000000)⟩, ⟨369, true, (22897/200000)⟩, ⟨78, true, (40383/200000)⟩, ⟨345, true, (8017/50000)⟩, ⟨46, true, (137999/1000000)⟩, ⟨69, true, (129059/1000000)⟩, ⟨149, true, (107173/1000000)⟩, ⟨139, true, (35479/250000)⟩, ⟨129, true, (27533/250000)⟩, ⟨57, true, (6923/40000)⟩, ⟨247, true, (150191/1000000)⟩, ⟨248, true, (133607/1000000)⟩, ⟨138, true, (283679/1000000)⟩, ⟨358, true, (37443/250000)⟩, ⟨126, true, (46729/500000)⟩, ⟨246, true, (136451/1000000)⟩, ⟨56, true, (218299/1000000)⟩, ⟨568, true, (40793/125000)⟩, ⟨356, true, (34129/100000)⟩, ⟨279, true, (348107/1000000)⟩, ⟨259, true, (105307/250000)⟩, ⟨14, true, (383753/1000000)⟩, ⟨249, true, (710397/1000000)⟩, ⟨124, true, (710397/1000000)⟩, ⟨35, true, (35901/50000)⟩, ⟨367, true, (15529/100000)⟩, ⟨478, true, (120467/1000000)⟩, ⟨468, true, (151267/1000000)⟩, ⟨17, true, (197753/1000000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 30, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 51, 57, 58, 59, 60, 63, 66, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 36, 34, 89, 87, 25, 70], ⟨169, true, (105617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [64, 1, 87, 90, 43, 13], ⟨56, true, (44243/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [65, 2, 88, 91, 66, 33], ⟨356, false, (502669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 3, 89, 92, 91, 21, 47], ⟨467, true, (28021/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [66, 78, 31, 92, 90, 49, 39], ⟨678, true, (28683/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 76, 51, 93, 19, 84, 35], ⟨378, true, (4739/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 10, 38, 39, 44, 78, 76], ⟨569, true, (3911/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 78, 15, 35, 47, 31], ⟨479, true, (47421/500000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (47421/500000)⟩, ⟨569, true, (3911/15625)⟩, ⟨378, true, (4739/31250)⟩, ⟨678, true, (28683/200000)⟩, ⟨467, true, (28021/250000)⟩, ⟨356, false, (502669/1000000)⟩, ⟨56, true, (44243/200000)⟩, ⟨169, true, (105617/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 79, 16, 36, 46, 80, 78], ⟨579, true, (25647/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 12, 90, 42, 100, 48, 96], ⟨16, true, (62117/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 13, 91, 43, 51, 36], ⟨126, true, (3747/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 3, 48, 39, 102, 50, 98], ⟨17, true, (104957/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [66, 5, 93, 96, 22, 52], ⟨246, true, (1367/10000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [67, 6, 94, 97, 70, 88, 37], ⟨146, false, (303599/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [61, 16, 96, 3, 19, 94, 32], ⟨346, true, (99357/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [62, 17, 97, 4, 44, 22, 59], ⟨468, true, (38907/250000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (38907/250000)⟩, ⟨346, true, (99357/500000)⟩, ⟨146, false, (303599/500000)⟩, ⟨246, true, (1367/10000)⟩, ⟨17, true, (104957/500000)⟩, ⟨126, true, (3747/40000)⟩, ⟨16, true, (62117/500000)⟩, ⟨579, true, (25647/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 85, 59, 93, 58, 14], ⟨57, true, (17377/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 86, 60, 94, 31, 76, 103], ⟨78, false, (206827/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [15, 87, 61, 95, 68, 37], ⟨379, false, (42737/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 88, 62, 96, 44, 89, 18], ⟨179, true, (1631/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [70, 11, 35, 97, 99, 93, 26], ⟨478, true, (30273/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 23, 17, 92, 62, 8], ⟨247, true, (152071/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [70, 89, 13, 90, 64, 36, 35], ⟨37, true, (398953/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [71, 90, 14, 91, 21, 109, 46], ⟨67, true, (14979/125000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (14979/125000)⟩, ⟨37, true, (398953/1000000)⟩, ⟨247, true, (152071/1000000)⟩, ⟨478, true, (30273/250000)⟩, ⟨179, true, (1631/15625)⟩, ⟨379, false, (42737/100000)⟩, ⟨78, false, (206827/500000)⟩, ⟨57, true, (17377/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨67, true, (14979/125000)⟩, ⟨37, true, (398953/1000000)⟩, ⟨247, true, (152071/1000000)⟩, ⟨478, true, (30273/250000)⟩, ⟨179, true, (1631/15625)⟩, ⟨379, false, (42737/100000)⟩, ⟨78, false, (206827/500000)⟩, ⟨57, true, (17377/100000)⟩, ⟨468, true, (38907/250000)⟩, ⟨346, true, (99357/500000)⟩, ⟨146, false, (303599/500000)⟩, ⟨246, true, (1367/10000)⟩, ⟨17, true, (104957/500000)⟩, ⟨16, true, (62117/500000)⟩, ⟨579, true, (25647/200000)⟩, ⟨479, true, (47421/500000)⟩, ⟨569, true, (3911/15625)⟩, ⟨378, true, (4739/31250)⟩, ⟨678, true, (28683/200000)⟩, ⟨467, true, (28021/250000)⟩, ⟨356, false, (502669/1000000)⟩, ⟨169, true, (105617/1000000)⟩, ⟨368, true, (76177/500000)⟩, ⟨679, true, (33793/200000)⟩, ⟨167, true, (181697/1000000)⟩, ⟨146, true, (415181/1000000)⟩, ⟨234, true, (13679/100000)⟩, ⟨258, true, (380601/1000000)⟩, ⟨239, true, (60097/200000)⟩, ⟨79, true, (208059/1000000)⟩, ⟨178, true, (115733/1000000)⟩, ⟨369, true, (22897/200000)⟩, ⟨78, true, (40383/200000)⟩, ⟨345, true, (8017/50000)⟩, ⟨46, true, (137999/1000000)⟩, ⟨149, true, (107173/1000000)⟩, ⟨129, true, (27533/250000)⟩, ⟨356, true, (34129/100000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨138, false, (325749905109/500000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5183205029/10000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 33, 35, 40, 41, 43, 44, 45, 46, 48, 50, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [39, 58, 14, 59, 37, 22, 31], ⟨367, true, (160059/1000000)⟩⟩, ⟨.polynomial 57, [1, 61], ⟨35, true, (359841/500000)⟩⟩, ⟨.polynomial 58, [75, 21], ⟨124, true, (355967/500000)⟩⟩, ⟨.polynomial 59, [76, 22], ⟨249, true, (355967/500000)⟩⟩, ⟨.polynomial 60, [85, 38, 15], ⟨24, true, (367699/1000000)⟩⟩, ⟨.polynomial 84, [86, 5, 78], ⟨27, true, (38229/125000)⟩⟩, ⟨.polynomial 61, [86, 40, 15], ⟨34, true, (429713/1000000)⟩⟩, ⟨.polynomial 85, [62, 8, 75], ⟨57, false, (354361/1000000)⟩⟩]
def state33 : List Endpoint := [⟨57, false, (354361/1000000)⟩, ⟨34, true, (429713/1000000)⟩, ⟨27, true, (38229/125000)⟩, ⟨24, true, (367699/1000000)⟩, ⟨249, true, (355967/500000)⟩, ⟨124, true, (355967/500000)⟩, ⟨35, true, (359841/500000)⟩, ⟨367, true, (160059/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [88, 21, 75], ⟨13, true, (155117/500000)⟩⟩, ⟨.polynomial 0, [89, 86, 31], ⟨38, true, (169177/500000)⟩⟩, ⟨.polynomial 63, [89, 22, 72], ⟨14, true, (197957/500000)⟩⟩, ⟨.polynomial 94, [90, 40, 26], ⟨49, true, (395901/1000000)⟩⟩, ⟨.polynomial 86, [19, 44, 71], ⟨58, true, (93737/200000)⟩⟩, ⟨.polynomial 1, [15, 87, 78], ⟨245, true, (338071/1000000)⟩⟩, ⟨.polynomial 66, [89, 86, 30], ⟨259, true, (27269/62500)⟩⟩, ⟨.polynomial 68, [88, 87, 38], ⟨279, true, (70993/200000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (70993/200000)⟩, ⟨259, true, (27269/62500)⟩, ⟨245, true, (338071/1000000)⟩, ⟨58, true, (93737/200000)⟩, ⟨49, true, (395901/1000000)⟩, ⟨14, true, (197957/500000)⟩, ⟨38, true, (169177/500000)⟩, ⟨13, true, (155117/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 69, [84, 15, 76], ⟨356, true, (346059/1000000)⟩⟩, ⟨.polynomial 70, [79, 20, 47], ⟨148, true, (13193/40000)⟩⟩, ⟨.polynomial 71, [21, 33, 76], ⟨489, true, (154467/500000)⟩⟩, ⟨.polynomial 72, [79, 78, 37], ⟨568, true, (65883/200000)⟩⟩, ⟨.polynomial 2, [18, 97, 100, 7, 74], ⟨56, true, (110827/500000)⟩⟩, ⟨.polynomial 3, [7, 93, 17, 96, 66], ⟨246, true, (137147/1000000)⟩⟩, ⟨.polynomial 87, [19, 94, 0, 58, 69], ⟨126, true, (11741/125000)⟩⟩, ⟨.polynomial 4, [21, 93, 13, 56, 79], ⟨358, true, (30767/200000)⟩⟩]
def state35 : List Endpoint := [⟨358, true, (30767/200000)⟩, ⟨126, true, (11741/125000)⟩, ⟨246, true, (137147/1000000)⟩, ⟨56, true, (110827/500000)⟩, ⟨568, true, (65883/200000)⟩, ⟨489, true, (154467/500000)⟩, ⟨148, true, (13193/40000)⟩, ⟨356, true, (346059/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 5, [15, 0, 14, 93, 79], ⟨138, true, (289111/1000000)⟩⟩, ⟨.polynomial 95, [105, 1, 15, 8, 80], ⟨368, true, (77629/500000)⟩⟩, ⟨.polynomial 8, [19, 7, 14, 96, 68], ⟨48, true, (106713/500000)⟩⟩, ⟨.polynomial 9, [53, 8, 23, 97, 69], ⟨248, true, (136521/1000000)⟩⟩, ⟨.polynomial 88, [25, 47, 6, 90, 38], ⟨247, true, (152423/1000000)⟩⟩, ⟨.polynomial 89, [0, 64, 25, 91, 77], ⟨479, true, (23821/250000)⟩⟩, ⟨.polynomial 74, [28, 90, 9, 98, 50], ⟨57, true, (87079/500000)⟩⟩, ⟨.polynomial 11, [113, 66, 109, 28, 83], ⟨129, true, (2763/25000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (2763/25000)⟩, ⟨57, true, (87079/500000)⟩, ⟨479, true, (23821/250000)⟩, ⟨247, true, (152423/1000000)⟩, ⟨248, true, (136521/1000000)⟩, ⟨48, true, (106713/500000)⟩, ⟨368, true, (77629/500000)⟩, ⟨138, true, (289111/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 13, [23, 93, 110, 101, 83], ⟨139, true, (17783/125000)⟩⟩, ⟨.polynomial 90, [27, 101, 34, 107, 25], ⟨237, true, (92483/500000)⟩⟩, ⟨.polynomial 15, [30, 95, 2, 97, 79], ⟨149, true, (4297/40000)⟩⟩, ⟨.polynomial 75, [110, 25, 15, 118, 62, 115, 90], ⟨268, true, (115203/1000000)⟩⟩, ⟨.polynomial 20, [33, 113, 18, 117, 8, 49, 80], ⟨46, true, (69381/500000)⟩⟩, ⟨.polynomial 21, [2, 118, 5, 0, 33, 50, 85], ⟨69, true, (13133/100000)⟩⟩, ⟨.polynomial 22, [109, 115, 20, 118, 108, 51, 78], ⟨46, true, (34701/250000)⟩⟩, ⟨.polynomial 91, [103, 40, 15, 118, 109, 8, 45], ⟨345, true, (40859/250000)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (40859/250000)⟩, ⟨46, true, (34701/250000)⟩, ⟨69, true, (13133/100000)⟩, ⟨46, true, (69381/500000)⟩, ⟨268, true, (115203/1000000)⟩, ⟨149, true, (4297/40000)⟩, ⟨237, true, (92483/500000)⟩, ⟨139, true, (17783/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨345, true, (40859/250000)⟩, ⟨46, true, (34701/250000)⟩, ⟨69, true, (13133/100000)⟩, ⟨268, true, (115203/1000000)⟩, ⟨149, true, (4297/40000)⟩, ⟨237, true, (92483/500000)⟩, ⟨139, true, (17783/125000)⟩, ⟨129, true, (2763/25000)⟩, ⟨57, true, (87079/500000)⟩, ⟨479, true, (23821/250000)⟩, ⟨247, true, (152423/1000000)⟩, ⟨248, true, (136521/1000000)⟩, ⟨48, true, (106713/500000)⟩, ⟨368, true, (77629/500000)⟩, ⟨138, true, (289111/1000000)⟩, ⟨358, true, (30767/200000)⟩, ⟨126, true, (11741/125000)⟩, ⟨246, true, (137147/1000000)⟩, ⟨56, true, (110827/500000)⟩, ⟨568, true, (65883/200000)⟩, ⟨148, true, (13193/40000)⟩, ⟨356, true, (346059/1000000)⟩, ⟨279, true, (70993/200000)⟩, ⟨259, true, (27269/62500)⟩, ⟨14, true, (197957/500000)⟩, ⟨38, true, (169177/500000)⟩, ⟨34, true, (429713/1000000)⟩, ⟨24, true, (367699/1000000)⟩, ⟨249, true, (355967/500000)⟩, ⟨124, true, (355967/500000)⟩, ⟨35, true, (359841/500000)⟩, ⟨367, true, (160059/1000000)⟩, ⟨37, true, (398953/1000000)⟩, ⟨478, true, (30273/250000)⟩, ⟨179, true, (1631/15625)⟩, ⟨379, false, (42737/100000)⟩, ⟨468, true, (38907/250000)⟩, ⟨17, true, (104957/500000)⟩, ⟨16, true, (62117/500000)⟩, ⟨579, true, (25647/200000)⟩, ⟨378, true, (4739/31250)⟩, ⟨169, true, (105617/1000000)⟩, ⟨167, true, (181697/1000000)⟩, ⟨146, true, (415181/1000000)⟩, ⟨234, true, (13679/100000)⟩, ⟨239, true, (60097/200000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 30, 33, 35, 36, 37, 38, 39, 41, 43, 44, 45, 48, 52, 53, 54, 57, 61, 64, 65, 66, 68, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [20, 32, 14, 85, 77, 37, 50], ⟨78, true, (208031/1000000)⟩⟩, ⟨.polynomial 27, [75, 29, 42, 45, 7, 18, 56], ⟨369, true, (57813/500000)⟩⟩, ⟨.polynomial 31, [32, 35, 17, 87, 27, 74, 59], ⟨347, true, (169781/1000000)⟩⟩, ⟨.polynomial 96, [80, 41, 15, 77, 28, 46, 66], ⟨168, true, (43639/200000)⟩⟩, ⟨.polynomial 77, [48, 69, 32, 44, 49, 37, 53], ⟨278, true, (197693/1000000)⟩⟩, ⟨.polynomial 92, [34, 70, 9, 0, 12, 38, 59], ⟨178, true, (14559/125000)⟩⟩, ⟨.polynomial 78, [33, 40, 30, 28, 94, 15, 61], ⟨79, true, (216757/1000000)⟩⟩, ⟨.polynomial 79, [33, 72, 84, 0, 32, 16, 42], ⟨48, true, (43223/200000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (43223/200000)⟩, ⟨79, true, (216757/1000000)⟩, ⟨178, true, (14559/125000)⟩, ⟨278, true, (197693/1000000)⟩, ⟨168, true, (43639/200000)⟩, ⟨347, true, (169781/1000000)⟩, ⟨369, true, (57813/500000)⟩, ⟨78, true, (208031/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 35, [38, 73, 23, 1, 33, 47, 65], ⟨379, true, (91751/500000)⟩⟩, ⟨.polynomial 80, [96, 92, 12], ⟨28, true, (301203/1000000)⟩⟩, ⟨.polynomial 39, [96, 93, 23], ⟨38, true, (170629/500000)⟩⟩, ⟨.polynomial 40, [97, 13, 9], ⟨39, true, (84989/250000)⟩⟩, ⟨.polynomial 42, [97, 5, 21], ⟨49, true, (405041/1000000)⟩⟩, ⟨.polynomial 81, [21, 12, 79], ⟨58, true, (475189/1000000)⟩⟩, ⟨.polynomial 43, [19, 94, 89], ⟨235, true, (185483/500000)⟩⟩, ⟨.polynomial 44, [97, 93, 13], ⟨239, true, (150813/500000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (150813/500000)⟩, ⟨235, true, (185483/500000)⟩, ⟨58, true, (475189/1000000)⟩, ⟨49, true, (405041/1000000)⟩, ⟨39, true, (84989/250000)⟩, ⟨38, true, (170629/500000)⟩, ⟨28, true, (301203/1000000)⟩, ⟨379, true, (91751/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [26, 96, 88], ⟨245, true, (338423/1000000)⟩⟩, ⟨.polynomial 47, [33, 96, 59], ⟨127, true, (2949/8000)⟩⟩, ⟨.polynomial 48, [34, 21, 14], ⟨128, true, (213663/500000)⟩⟩, ⟨.polynomial 51, [88, 52, 13], ⟨148, true, (82641/250000)⟩⟩, ⟨.polynomial 93, [53, 29, 85], ⟨489, true, (4834/15625)⟩⟩, ⟨.polynomial 55, [6, 77], ⟨234, true, (138907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 25, 105, 109, 46, 51, 2], ⟨146, true, (16773/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 26, 106, 110, 10, 51, 2], ⟨469, true, (204707/500000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (204707/500000)⟩, ⟨146, true, (16773/40000)⟩, ⟨234, true, (138907/1000000)⟩, ⟨489, true, (4834/15625)⟩, ⟨148, true, (82641/250000)⟩, ⟨128, true, (213663/500000)⟩, ⟨127, true, (2949/8000)⟩, ⟨245, true, (338423/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 27, 107, 111, 61, 6, 18], ⟨167, true, (37421/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [89, 28, 108, 112, 18, 47, 90], ⟨679, true, (172727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [88, 47, 44, 112, 15, 41], ⟨368, true, (31289/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 48, 45, 113, 111, 33, 95], ⟨169, true, (52951/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [90, 103, 36, 60, 117, 13], ⟨237, true, (185093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [90, 2, 112, 115, 59, 15], ⟨56, true, (222867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [91, 3, 113, 116, 92, 45], ⟨356, false, (501911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 4, 114, 117, 116, 28, 64], ⟨467, true, (1407/12500)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (1407/12500)⟩, ⟨356, false, (501911/1000000)⟩, ⟨56, true, (222867/1000000)⟩, ⟨237, true, (185093/1000000)⟩, ⟨169, true, (52951/500000)⟩, ⟨368, true, (31289/200000)⟩, ⟨679, true, (172727/1000000)⟩, ⟨167, true, (37421/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [92, 104, 40, 117, 115, 68, 51], ⟨678, true, (36293/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [92, 102, 70, 118, 23, 44, 14], ⟨278, true, (98989/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [93, 103, 71, 119, 23, 111, 48], ⟨378, true, (152957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [90, 12, 51, 52, 58, 105, 103], ⟨569, true, (259171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [91, 105, 18, 46, 64, 40], ⟨479, true, (2979/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [92, 106, 19, 47, 60, 107, 105], ⟨579, true, (64927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [92, 14, 116, 55, 126, 62, 122], ⟨16, true, (125541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [93, 15, 117, 56, 68, 46], ⟨126, true, (9399/100000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (9399/100000)⟩, ⟨16, true, (125541/1000000)⟩, ⟨579, true, (64927/500000)⟩, ⟨479, true, (2979/31250)⟩, ⟨569, true, (259171/1000000)⟩, ⟨378, true, (152957/1000000)⟩, ⟨278, true, (98989/500000)⟩, ⟨678, true, (36293/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨126, true, (9399/100000)⟩, ⟨16, true, (125541/1000000)⟩, ⟨579, true, (64927/500000)⟩, ⟨479, true, (2979/31250)⟩, ⟨569, true, (259171/1000000)⟩, ⟨378, true, (152957/1000000)⟩, ⟨278, true, (98989/500000)⟩, ⟨678, true, (36293/250000)⟩, ⟨467, true, (1407/12500)⟩, ⟨356, false, (501911/1000000)⟩, ⟨56, true, (222867/1000000)⟩, ⟨237, true, (185093/1000000)⟩, ⟨169, true, (52951/500000)⟩, ⟨368, true, (31289/200000)⟩, ⟨679, true, (172727/1000000)⟩, ⟨167, true, (37421/200000)⟩, ⟨146, true, (16773/40000)⟩, ⟨234, true, (138907/1000000)⟩, ⟨489, true, (4834/15625)⟩, ⟨148, true, (82641/250000)⟩, ⟨245, true, (338423/1000000)⟩, ⟨239, true, (150813/500000)⟩, ⟨39, true, (84989/250000)⟩, ⟨38, true, (170629/500000)⟩, ⟨379, true, (91751/500000)⟩, ⟨48, true, (43223/200000)⟩, ⟨178, true, (14559/125000)⟩, ⟨369, true, (57813/500000)⟩, ⟨78, true, (208031/1000000)⟩, ⟨345, true, (40859/250000)⟩, ⟨46, true, (34701/250000)⟩, ⟨69, true, (13133/100000)⟩, ⟨149, true, (4297/40000)⟩, ⟨139, true, (17783/125000)⟩, ⟨129, true, (2763/25000)⟩, ⟨247, true, (152423/1000000)⟩, ⟨248, true, (136521/1000000)⟩, ⟨356, true, (346059/1000000)⟩, ⟨279, true, (70993/200000)⟩, ⟨14, true, (197957/500000)⟩, ⟨249, true, (355967/500000)⟩, ⟨124, true, (355967/500000)⟩, ⟨35, true, (359841/500000)⟩, ⟨367, true, (160059/1000000)⟩, ⟨478, true, (30273/250000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 28, 29, 31, 32, 34, 38, 39, 40, 41, 42, 44, 46, 47, 50, 51, 61, 62, 64, 68, 69, 70, 71, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 3, 38, 35, 87, 39, 83], ⟨17, true, (54301/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [52, 5, 78, 81, 21, 41], ⟨246, true, (137193/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [53, 6, 79, 82, 56, 74, 34], ⟨146, false, (121433/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [48, 18, 81, 3, 39, 22, 47], ⟨468, true, (157169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 70, 47, 78, 46, 14], ⟨57, true, (87323/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 71, 48, 79, 28, 61, 87], ⟨78, false, (82461/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [15, 72, 49, 80, 39, 73, 18], ⟨179, true, (52259/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [54, 9, 31, 81, 83, 77, 25], ⟨478, true, (60631/500000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (60631/500000)⟩, ⟨179, true, (52259/500000)⟩, ⟨78, false, (82461/200000)⟩, ⟨57, true, (87323/500000)⟩, ⟨468, true, (157169/1000000)⟩, ⟨146, false, (121433/200000)⟩, ⟨246, true, (137193/1000000)⟩, ⟨17, true, (54301/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 23, 16, 76, 49, 6], ⟨247, true, (38249/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 73, 11, 74, 51, 32, 31], ⟨37, true, (100569/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [56, 74, 12, 75, 20, 92, 41], ⟨67, true, (15059/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 75, 13, 76, 48, 24, 38], ⟨367, true, (162573/1000000)⟩⟩, ⟨.polynomial 57, [1, 78], ⟨35, true, (360161/500000)⟩⟩, ⟨.polynomial 58, [91, 21], ⟨124, true, (71241/100000)⟩⟩, ⟨.polynomial 59, [92, 22], ⟨249, true, (71241/100000)⟩⟩, ⟨.polynomial 60, [101, 45, 13], ⟨24, true, (368997/1000000)⟩⟩]
def state44 : List Endpoint := [⟨24, true, (368997/1000000)⟩, ⟨249, true, (71241/100000)⟩, ⟨124, true, (71241/100000)⟩, ⟨35, true, (360161/500000)⟩, ⟨367, true, (162573/1000000)⟩, ⟨67, true, (15059/125000)⟩, ⟨37, true, (100569/250000)⟩, ⟨247, true, (38249/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 84, [102, 5, 94], ⟨27, true, (38309/125000)⟩⟩, ⟨.polynomial 85, [78, 7, 91], ⟨57, false, (175519/500000)⟩⟩, ⟨.polynomial 62, [103, 19, 91], ⟨13, true, (311541/1000000)⟩⟩, ⟨.polynomial 0, [104, 101, 32], ⟨38, true, (68489/200000)⟩⟩, ⟨.polynomial 63, [104, 19, 88], ⟨14, true, (100801/250000)⟩⟩, ⟨.polynomial 86, [16, 49, 86], ⟨58, true, (475677/1000000)⟩⟩, ⟨.polynomial 64, [33, 101, 96], ⟨235, true, (371093/1000000)⟩⟩, ⟨.polynomial 1, [14, 102, 94], ⟨245, true, (84749/250000)⟩⟩]
def state45 : List Endpoint := [⟨245, true, (84749/250000)⟩, ⟨235, true, (371093/1000000)⟩, ⟨58, true, (475677/1000000)⟩, ⟨14, true, (100801/250000)⟩, ⟨38, true, (68489/200000)⟩, ⟨13, true, (311541/1000000)⟩, ⟨57, false, (175519/500000)⟩, ⟨27, true, (38309/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [103, 30, 89], ⟨258, true, (191989/500000)⟩⟩, ⟨.polynomial 66, [105, 102, 29], ⟨259, true, (445171/1000000)⟩⟩, ⟨.polynomial 68, [104, 103, 40], ⟨279, true, (358727/1000000)⟩⟩, ⟨.polynomial 69, [101, 15, 93], ⟨356, true, (348573/1000000)⟩⟩, ⟨.polynomial 70, [96, 20, 54], ⟨148, true, (165367/500000)⟩⟩, ⟨.polynomial 71, [21, 32, 93], ⟨489, true, (30959/100000)⟩⟩, ⟨.polynomial 72, [96, 95, 37], ⟨568, true, (82793/250000)⟩⟩, ⟨.polynomial 2, [18, 113, 116, 9, 91], ⟨56, true, (111539/500000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (111539/500000)⟩, ⟨568, true, (82793/250000)⟩, ⟨489, true, (30959/100000)⟩, ⟨148, true, (165367/500000)⟩, ⟨356, true, (348573/1000000)⟩, ⟨279, true, (358727/1000000)⟩, ⟨259, true, (445171/1000000)⟩, ⟨258, true, (191989/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨56, true, (111539/500000)⟩, ⟨568, true, (82793/250000)⟩, ⟨489, true, (30959/100000)⟩, ⟨148, true, (165367/500000)⟩, ⟨356, true, (348573/1000000)⟩, ⟨279, true, (358727/1000000)⟩, ⟨259, true, (445171/1000000)⟩, ⟨258, true, (191989/500000)⟩, ⟨245, true, (84749/250000)⟩, ⟨235, true, (371093/1000000)⟩, ⟨14, true, (100801/250000)⟩, ⟨38, true, (68489/200000)⟩, ⟨13, true, (311541/1000000)⟩, ⟨57, false, (175519/500000)⟩, ⟨27, true, (38309/125000)⟩, ⟨24, true, (368997/1000000)⟩, ⟨249, true, (71241/100000)⟩, ⟨124, true, (71241/100000)⟩, ⟨35, true, (360161/500000)⟩, ⟨367, true, (162573/1000000)⟩, ⟨37, true, (100569/250000)⟩, ⟨478, true, (60631/500000)⟩, ⟨179, true, (52259/500000)⟩, ⟨78, false, (82461/200000)⟩, ⟨468, true, (157169/1000000)⟩, ⟨146, false, (121433/200000)⟩, ⟨17, true, (54301/250000)⟩, ⟨16, true, (125541/1000000)⟩, ⟨579, true, (64927/500000)⟩, ⟨378, true, (152957/1000000)⟩, ⟨467, true, (1407/12500)⟩, ⟨356, false, (501911/1000000)⟩, ⟨169, true, (52951/500000)⟩, ⟨167, true, (37421/200000)⟩, ⟨146, true, (16773/40000)⟩, ⟨234, true, (138907/1000000)⟩, ⟨239, true, (150813/500000)⟩, ⟨48, true, (43223/200000)⟩, ⟨345, true, (40859/250000)⟩, ⟨149, true, (4297/40000)⟩, ⟨129, true, (2763/25000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 31, 33, 34, 37, 40, 41, 44, 47, 48, 49, 53, 57, 61, 64, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [8, 73, 16, 76, 47], ⟨246, true, (13733/100000)⟩⟩, ⟨.polynomial 87, [18, 74, 0, 41, 50], ⟨126, true, (5879/62500)⟩⟩, ⟨.polynomial 4, [20, 74, 13, 40, 60], ⟨358, true, (15609/100000)⟩⟩, ⟨.polynomial 5, [15, 0, 14, 74, 60], ⟨138, true, (292993/1000000)⟩⟩, ⟨.polynomial 95, [85, 1, 15, 8, 61], ⟨368, true, (31639/200000)⟩⟩, ⟨.polynomial 9, [40, 7, 21, 77, 49], ⟨248, true, (27503/200000)⟩⟩, ⟨.polynomial 88, [23, 36, 5, 70, 31], ⟨247, true, (30621/200000)⟩⟩, ⟨.polynomial 89, [0, 46, 23, 71, 57], ⟨479, true, (11933/125000)⟩⟩]
def state47 : List Endpoint := [⟨479, true, (11933/125000)⟩, ⟨247, true, (30621/200000)⟩, ⟨248, true, (27503/200000)⟩, ⟨368, true, (31639/200000)⟩, ⟨138, true, (292993/1000000)⟩, ⟨358, true, (15609/100000)⟩, ⟨126, true, (5879/62500)⟩, ⟨246, true, (13733/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 74, [26, 70, 8, 78, 39], ⟨57, true, (43701/250000)⟩⟩, ⟨.polynomial 11, [92, 48, 88, 26, 63], ⟨129, true, (55309/500000)⟩⟩, ⟨.polynomial 13, [22, 73, 89, 81, 63], ⟨139, true, (17809/125000)⟩⟩, ⟨.polynomial 90, [25, 81, 31, 86, 24], ⟨237, true, (187767/1000000)⟩⟩, ⟨.polynomial 15, [28, 75, 2, 77, 59], ⟨149, true, (43/400)⟩⟩, ⟨.polynomial 75, [89, 24, 14, 97, 20, 94, 70], ⟨268, true, (116217/1000000)⟩⟩, ⟨.polynomial 20, [31, 92, 17, 96, 8, 41, 60], ⟨46, true, (17411/125000)⟩⟩, ⟨.polynomial 21, [2, 97, 5, 0, 31, 42, 65], ⟨69, true, (33141/250000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (33141/250000)⟩, ⟨46, true, (17411/125000)⟩, ⟨268, true, (116217/1000000)⟩, ⟨149, true, (43/400)⟩, ⟨237, true, (187767/1000000)⟩, ⟨139, true, (17809/125000)⟩, ⟨129, true, (55309/500000)⟩, ⟨57, true, (43701/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 91, [82, 36, 13, 96, 88, 7, 39], ⟨345, true, (82687/500000)⟩⟩, ⟨.polynomial 76, [20, 37, 13, 97, 89, 43, 62], ⟨78, true, (210953/1000000)⟩⟩, ⟨.polynomial 97, [87, 24, 50, 27, 7, 94, 66], ⟨369, true, (117529/1000000)⟩⟩, ⟨.polynomial 31, [37, 40, 16, 99, 30, 86, 71], ⟨347, true, (17079/100000)⟩⟩, ⟨.polynomial 96, [92, 47, 57, 89, 31, 54, 78], ⟨168, true, (1781/8000)⟩⟩, ⟨.polynomial 77, [56, 81, 37, 50, 57, 42, 65], ⟨278, true, (49861/250000)⟩⟩, ⟨.polynomial 92, [39, 82, 9, 0, 12, 43, 71], ⟨178, true, (116793/1000000)⟩⟩, ⟨.polynomial 78, [38, 45, 33, 28, 106, 15, 73], ⟨79, true, (6929/31250)⟩⟩]
def state49 : List Endpoint := [⟨79, true, (6929/31250)⟩, ⟨178, true, (116793/1000000)⟩, ⟨278, true, (49861/250000)⟩, ⟨168, true, (1781/8000)⟩, ⟨347, true, (17079/100000)⟩, ⟨369, true, (117529/1000000)⟩, ⟨78, true, (210953/1000000)⟩, ⟨345, true, (82687/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 35, [42, 84, 21, 0, 35, 52, 76], ⟨379, true, (46643/250000)⟩⟩, ⟨.polynomial 80, [107, 103, 11], ⟨28, true, (302217/1000000)⟩⟩, ⟨.polynomial 39, [107, 104, 21], ⟨38, true, (68839/200000)⟩⟩, ⟨.polynomial 40, [108, 11, 8], ⟨39, true, (343093/1000000)⟩⟩, ⟨.polynomial 42, [108, 4, 20], ⟨49, true, (25637/62500)⟩⟩, ⟨.polynomial 81, [20, 11, 90], ⟨58, true, (478757/1000000)⟩⟩, ⟨.polynomial 43, [18, 105, 100], ⟨235, true, (373767/1000000)⟩⟩, ⟨.polynomial 44, [108, 104, 12], ⟨239, true, (303529/1000000)⟩⟩]
def state50 : List Endpoint := [⟨239, true, (303529/1000000)⟩, ⟨235, true, (373767/1000000)⟩, ⟨58, true, (478757/1000000)⟩, ⟨49, true, (25637/62500)⟩, ⟨39, true, (343093/1000000)⟩, ⟨38, true, (68839/200000)⟩, ⟨28, true, (302217/1000000)⟩, ⟨379, true, (46643/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [25, 107, 99], ⟨245, true, (67821/200000)⟩⟩, ⟨.polynomial 47, [31, 107, 66], ⟨127, true, (374169/1000000)⟩⟩, ⟨.polynomial 48, [32, 20, 13], ⟨128, true, (216453/500000)⟩⟩, ⟨.polynomial 51, [99, 56, 12], ⟨148, true, (66211/200000)⟩⟩, ⟨.polynomial 93, [57, 28, 96], ⟨489, true, (154863/500000)⟩⟩, ⟨.polynomial 55, [6, 88], ⟨234, true, (34989/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [97, 24, 116, 120, 48, 55, 2], ⟨146, true, (421581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [98, 25, 117, 121, 10, 55, 2], ⟨469, true, (20557/50000)⟩⟩]
def state51 : List Endpoint := [⟨469, true, (20557/50000)⟩, ⟨146, true, (421581/1000000)⟩, ⟨234, true, (34989/250000)⟩, ⟨489, true, (154863/500000)⟩, ⟨148, true, (66211/200000)⟩, ⟨128, true, (216453/500000)⟩, ⟨127, true, (374169/1000000)⟩, ⟨245, true, (67821/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨469, true, (20557/50000)⟩, ⟨146, true, (421581/1000000)⟩, ⟨234, true, (34989/250000)⟩, ⟨489, true, (154863/500000)⟩, ⟨148, true, (66211/200000)⟩, ⟨128, true, (216453/500000)⟩, ⟨127, true, (374169/1000000)⟩, ⟨245, true, (67821/200000)⟩, ⟨239, true, (303529/1000000)⟩, ⟨235, true, (373767/1000000)⟩, ⟨58, true, (478757/1000000)⟩, ⟨39, true, (343093/1000000)⟩, ⟨38, true, (68839/200000)⟩, ⟨28, true, (302217/1000000)⟩, ⟨379, true, (46643/250000)⟩, ⟨79, true, (6929/31250)⟩, ⟨178, true, (116793/1000000)⟩, ⟨347, true, (17079/100000)⟩, ⟨369, true, (117529/1000000)⟩, ⟨78, true, (210953/1000000)⟩, ⟨345, true, (82687/500000)⟩, ⟨69, true, (33141/250000)⟩, ⟨46, true, (17411/125000)⟩, ⟨268, true, (116217/1000000)⟩, ⟨149, true, (43/400)⟩, ⟨139, true, (17809/125000)⟩, ⟨129, true, (55309/500000)⟩, ⟨57, true, (43701/250000)⟩, ⟨247, true, (30621/200000)⟩, ⟨248, true, (27503/200000)⟩, ⟨138, true, (292993/1000000)⟩, ⟨358, true, (15609/100000)⟩, ⟨126, true, (5879/62500)⟩, ⟨246, true, (13733/100000)⟩, ⟨56, true, (111539/500000)⟩, ⟨568, true, (82793/250000)⟩, ⟨356, true, (348573/1000000)⟩, ⟨279, true, (358727/1000000)⟩, ⟨259, true, (445171/1000000)⟩, ⟨14, true, (100801/250000)⟩, ⟨249, true, (71241/100000)⟩, ⟨124, true, (71241/100000)⟩, ⟨35, true, (360161/500000)⟩, ⟨367, true, (162573/1000000)⟩, ⟨37, true, (100569/250000)⟩, ⟨478, true, (60631/500000)⟩, ⟨468, true, (157169/1000000)⟩, ⟨17, true, (54301/250000)⟩, ⟨127, false, (619983/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 44, 45, 46, 50, 56, 57, 58, 59, 60, 61, 64, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [66, 23, 85, 89, 47, 6, 16], ⟨167, true, (190297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [67, 24, 86, 90, 16, 38, 68], ⟨679, true, (174901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [66, 38, 36, 90, 14, 33], ⟨368, true, (39729/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 39, 37, 91, 89, 28, 73], ⟨169, true, (2651/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [68, 81, 31, 48, 95, 13], ⟨237, true, (187881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [68, 2, 90, 93, 47, 15], ⟨56, true, (55913/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 3, 91, 94, 70, 37], ⟨356, false, (501491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 4, 92, 95, 94, 24, 52], ⟨467, true, (5639/50000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (5639/50000)⟩, ⟨356, false, (501491/1000000)⟩, ⟨56, true, (55913/250000)⟩, ⟨237, true, (187881/1000000)⟩, ⟨169, true, (2651/25000)⟩, ⟨368, true, (39729/250000)⟩, ⟨679, true, (174901/1000000)⟩, ⟨167, true, (190297/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 82, 35, 95, 93, 54, 43], ⟨678, true, (145923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [70, 80, 56, 96, 22, 38, 14], ⟨278, true, (99797/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [71, 81, 57, 97, 22, 89, 40], ⟨378, true, (153877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [68, 12, 43, 44, 68], ⟨126, false, (307399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 13, 44, 45, 50, 84, 82], ⟨569, true, (13219/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 84, 19, 41, 53, 37], ⟨479, true, (95477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [71, 85, 20, 42, 52, 86, 84], ⟨579, true, (65403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 15, 95, 48, 105, 54, 101], ⟨16, true, (31581/250000)⟩⟩]
def state53 : List Endpoint := [⟨16, true, (31581/250000)⟩, ⟨579, true, (65403/500000)⟩, ⟨479, true, (95477/1000000)⟩, ⟨569, true, (13219/50000)⟩, ⟨126, false, (307399/1000000)⟩, ⟨378, true, (153877/1000000)⟩, ⟨278, true, (99797/500000)⟩, ⟨678, true, (145923/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [72, 16, 96, 49, 57, 42], ⟨126, true, (294/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 3, 54, 45, 107, 56, 103], ⟨17, true, (221541/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [72, 5, 98, 101, 25, 58], ⟨246, true, (2146/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [73, 6, 99, 102, 76, 94, 43], ⟨146, false, (121431/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [68, 19, 101, 3, 49, 24, 65], ⟨468, true, (3943/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 90, 64, 98, 63, 15], ⟨57, true, (175057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 91, 65, 99, 34, 81, 107], ⟨78, false, (8229/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 92, 66, 100, 48, 93, 19], ⟨179, true, (6537/62500)⟩⟩]
def state54 : List Endpoint := [⟨179, true, (6537/62500)⟩, ⟨78, false, (8229/20000)⟩, ⟨57, true, (175057/1000000)⟩, ⟨468, true, (3943/25000)⟩, ⟨146, false, (121431/200000)⟩, ⟨246, true, (2146/15625)⟩, ⟨17, true, (221541/1000000)⟩, ⟨126, true, (294/3125)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨179, true, (6537/62500)⟩, ⟨78, false, (8229/20000)⟩, ⟨57, true, (175057/1000000)⟩, ⟨468, true, (3943/25000)⟩, ⟨146, false, (121431/200000)⟩, ⟨246, true, (2146/15625)⟩, ⟨17, true, (221541/1000000)⟩, ⟨16, true, (31581/250000)⟩, ⟨579, true, (65403/500000)⟩, ⟨479, true, (95477/1000000)⟩, ⟨569, true, (13219/50000)⟩, ⟨126, false, (307399/1000000)⟩, ⟨378, true, (153877/1000000)⟩, ⟨278, true, (99797/500000)⟩, ⟨678, true, (145923/1000000)⟩, ⟨467, true, (5639/50000)⟩, ⟨356, false, (501491/1000000)⟩, ⟨56, true, (55913/250000)⟩, ⟨237, true, (187881/1000000)⟩, ⟨169, true, (2651/25000)⟩, ⟨368, true, (39729/250000)⟩, ⟨679, true, (174901/1000000)⟩, ⟨167, true, (190297/1000000)⟩, ⟨234, true, (34989/250000)⟩, ⟨489, true, (154863/500000)⟩, ⟨239, true, (303529/1000000)⟩, ⟨39, true, (343093/1000000)⟩, ⟨38, true, (68839/200000)⟩, ⟨379, true, (46643/250000)⟩, ⟨178, true, (116793/1000000)⟩, ⟨369, true, (117529/1000000)⟩, ⟨78, true, (210953/1000000)⟩, ⟨345, true, (82687/500000)⟩, ⟨69, true, (33141/250000)⟩, ⟨46, true, (17411/125000)⟩, ⟨149, true, (43/400)⟩, ⟨129, true, (55309/500000)⟩, ⟨356, true, (348573/1000000)⟩, ⟨124, true, (71241/100000)⟩, ⟨35, true, (360161/500000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 32, 35, 36, 38, 40, 42, 43, 44, 45, 46, 48, 50, 60, 65, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [41, 8, 28, 68, 70, 64, 24], ⟨478, true, (121307/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 23, 16, 63, 39, 6], ⟨247, true, (19171/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 24, 17, 64, 50, 13], ⟨127, false, (619781/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [43, 61, 11, 62, 42, 30, 29], ⟨37, true, (404961/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [44, 62, 12, 63, 21, 80, 37], ⟨67, true, (60401/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [45, 63, 13, 64, 42, 25, 35], ⟨367, true, (6591/40000)⟩⟩, ⟨.polynomial 57, [1, 66], ⟨35, true, (180163/250000)⟩⟩, ⟨.polynomial 58, [79, 22], ⟨124, true, (71263/100000)⟩⟩]
def state55 : List Endpoint := [⟨124, true, (71263/100000)⟩, ⟨35, true, (180163/250000)⟩, ⟨367, true, (6591/40000)⟩, ⟨67, true, (60401/500000)⟩, ⟨37, true, (404961/1000000)⟩, ⟨127, false, (619781/1000000)⟩, ⟨247, true, (19171/125000)⟩, ⟨478, true, (121307/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [80, 23], ⟨249, true, (71263/100000)⟩⟩, ⟨.polynomial 60, [89, 43, 14], ⟨24, true, (11551/31250)⟩⟩, ⟨.polynomial 84, [90, 5, 82], ⟨27, true, (153401/500000)⟩⟩, ⟨.polynomial 85, [66, 7, 79], ⟨57, false, (348353/1000000)⟩⟩, ⟨.polynomial 62, [91, 19, 79], ⟨13, true, (78081/250000)⟩⟩, ⟨.polynomial 0, [92, 89, 33], ⟨38, true, (86229/250000)⟩⟩, ⟨.polynomial 63, [92, 20, 76], ⟨14, true, (407541/1000000)⟩⟩, ⟨.polynomial 86, [17, 46, 74], ⟨58, true, (47901/100000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (47901/100000)⟩, ⟨14, true, (407541/1000000)⟩, ⟨38, true, (86229/250000)⟩, ⟨13, true, (78081/250000)⟩, ⟨57, false, (348353/1000000)⟩, ⟨27, true, (153401/500000)⟩, ⟨24, true, (11551/31250)⟩, ⟨249, true, (71263/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 64, [34, 89, 84], ⟨235, true, (373881/1000000)⟩⟩, ⟨.polynomial 1, [15, 90, 82], ⟨245, true, (42421/125000)⟩⟩, ⟨.polynomial 65, [91, 31, 77], ⟨258, true, (192797/500000)⟩⟩, ⟨.polynomial 66, [93, 90, 29], ⟨259, true, (22519/50000)⟩⟩, ⟨.polynomial 68, [92, 91, 41], ⟨279, true, (360901/1000000)⟩⟩, ⟨.polynomial 69, [89, 15, 81], ⟨356, true, (14031/40000)⟩⟩, ⟨.polynomial 70, [84, 21, 51], ⟨148, true, (3311/10000)⟩⟩, ⟨.polynomial 71, [22, 32, 81], ⟨489, true, (38723/125000)⟩⟩]
def state57 : List Endpoint := [⟨489, true, (38723/125000)⟩, ⟨148, true, (3311/10000)⟩, ⟨356, true, (14031/40000)⟩, ⟨279, true, (360901/1000000)⟩, ⟨259, true, (22519/50000)⟩, ⟨258, true, (192797/500000)⟩, ⟨245, true, (42421/125000)⟩, ⟨235, true, (373881/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 72, [84, 83, 38], ⟨568, true, (331923/1000000)⟩⟩, ⟨.polynomial 2, [18, 101, 104, 9, 79], ⟨56, true, (223761/1000000)⟩⟩, ⟨.polynomial 3, [8, 97, 17, 100, 71], ⟨246, true, (137407/1000000)⟩⟩, ⟨.polynomial 87, [19, 98, 0, 63, 74], ⟨126, true, (94113/1000000)⟩⟩, ⟨.polynomial 4, [21, 98, 14, 60, 84], ⟨358, true, (15749/100000)⟩⟩, ⟨.polynomial 5, [16, 0, 15, 98, 84], ⟨138, true, (295353/1000000)⟩⟩, ⟨.polynomial 95, [109, 1, 16, 8, 85], ⟨368, true, (20033/125000)⟩⟩, ⟨.polynomial 9, [54, 7, 22, 101, 73], ⟨248, true, (137983/1000000)⟩⟩]
def state58 : List Endpoint := [⟨248, true, (137983/1000000)⟩, ⟨368, true, (20033/125000)⟩, ⟨138, true, (295353/1000000)⟩, ⟨358, true, (15749/100000)⟩, ⟨126, true, (94113/1000000)⟩, ⟨246, true, (137407/1000000)⟩, ⟨56, true, (223761/1000000)⟩, ⟨568, true, (331923/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 88, [24, 47, 5, 94, 36], ⟨247, true, (153419/1000000)⟩⟩, ⟨.polynomial 89, [0, 68, 24, 95, 81], ⟨479, true, (95539/1000000)⟩⟩, ⟨.polynomial 74, [27, 94, 8, 102, 50], ⟨57, true, (87569/500000)⟩⟩, ⟨.polynomial 11, [116, 70, 112, 27, 87], ⟨129, true, (55329/500000)⟩⟩, ⟨.polynomial 13, [23, 97, 113, 105, 87], ⟨139, true, (142597/1000000)⟩⟩, ⟨.polynomial 90, [26, 105, 33, 110, 25], ⟨237, true, (190019/1000000)⟩⟩, ⟨.polynomial 15, [29, 99, 2, 101, 83], ⟨149, true, (53767/500000)⟩⟩, ⟨.polynomial 75, [113, 25, 14, 121, 20, 118, 94], ⟨268, true, (29187/250000)⟩⟩]
def state59 : List Endpoint := [⟨268, true, (29187/250000)⟩, ⟨149, true, (53767/500000)⟩, ⟨237, true, (190019/1000000)⟩, ⟨139, true, (142597/1000000)⟩, ⟨129, true, (55329/500000)⟩, ⟨57, true, (87569/500000)⟩, ⟨479, true, (95539/1000000)⟩, ⟨247, true, (153419/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨268, true, (29187/250000)⟩, ⟨149, true, (53767/500000)⟩, ⟨237, true, (190019/1000000)⟩, ⟨139, true, (142597/1000000)⟩, ⟨129, true, (55329/500000)⟩, ⟨57, true, (87569/500000)⟩, ⟨479, true, (95539/1000000)⟩, ⟨247, true, (153419/1000000)⟩, ⟨248, true, (137983/1000000)⟩, ⟨368, true, (20033/125000)⟩, ⟨138, true, (295353/1000000)⟩, ⟨358, true, (15749/100000)⟩, ⟨126, true, (94113/1000000)⟩, ⟨246, true, (137407/1000000)⟩, ⟨56, true, (223761/1000000)⟩, ⟨568, true, (331923/1000000)⟩, ⟨148, true, (3311/10000)⟩, ⟨356, true, (14031/40000)⟩, ⟨279, true, (360901/1000000)⟩, ⟨259, true, (22519/50000)⟩, ⟨235, true, (373881/1000000)⟩, ⟨14, true, (407541/1000000)⟩, ⟨38, true, (86229/250000)⟩, ⟨24, true, (11551/31250)⟩, ⟨249, true, (71263/100000)⟩, ⟨124, true, (71263/100000)⟩, ⟨35, true, (180163/250000)⟩, ⟨367, true, (6591/40000)⟩, ⟨37, true, (404961/1000000)⟩, ⟨127, false, (619781/1000000)⟩, ⟨478, true, (121307/1000000)⟩, ⟨179, true, (6537/62500)⟩, ⟨78, false, (8229/20000)⟩, ⟨468, true, (3943/25000)⟩, ⟨17, true, (221541/1000000)⟩, ⟨16, true, (31581/250000)⟩, ⟨579, true, (65403/500000)⟩, ⟨378, true, (153877/1000000)⟩, ⟨169, true, (2651/25000)⟩, ⟨167, true, (190297/1000000)⟩, ⟨234, true, (34989/250000)⟩, ⟨239, true, (303529/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 26, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 43, 46, 47, 48, 52, 59, 62, 63, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 20, [25, 78, 16, 82, 8, 35, 46], ⟨46, true, (69779/500000)⟩⟩, ⟨.polynomial 21, [2, 83, 5, 0, 25, 36, 51], ⟨69, true, (26657/200000)⟩⟩, ⟨.polynomial 91, [68, 30, 13, 82, 74, 7, 34], ⟨345, true, (166717/1000000)⟩⟩, ⟨.polynomial 76, [19, 31, 13, 83, 75, 37, 48], ⟨78, true, (212893/1000000)⟩⟩, ⟨.polynomial 97, [73, 23, 42, 24, 7, 80, 52], ⟨369, true, (118583/1000000)⟩⟩, ⟨.polynomial 31, [31, 35, 16, 85, 27, 72, 57], ⟨347, true, (85671/500000)⟩⟩, ⟨.polynomial 77, [46, 66, 30, 43, 47, 36, 50], ⟨278, true, (100371/500000)⟩⟩, ⟨.polynomial 92, [32, 67, 8, 0, 11, 37, 56], ⟨178, true, (116997/1000000)⟩⟩]
def state60 : List Endpoint := [⟨178, true, (116997/1000000)⟩, ⟨278, true, (100371/500000)⟩, ⟨347, true, (85671/500000)⟩, ⟨369, true, (118583/1000000)⟩, ⟨78, true, (212893/1000000)⟩, ⟨345, true, (166717/1000000)⟩, ⟨69, true, (26657/200000)⟩, ⟨46, true, (69779/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 78, [31, 39, 29, 26, 91, 14, 58], ⟨79, true, (224663/1000000)⟩⟩, ⟨.polynomial 35, [35, 69, 20, 0, 31, 45, 61], ⟨379, true, (188427/1000000)⟩⟩, ⟨.polynomial 39, [91, 88, 19], ⟨38, true, (43283/125000)⟩⟩, ⟨.polynomial 40, [92, 9, 6], ⟨39, true, (86217/250000)⟩⟩, ⟨.polynomial 42, [92, 3, 18], ⟨49, true, (206601/500000)⟩⟩, ⟨.polynomial 81, [18, 9, 74], ⟨58, true, (481031/1000000)⟩⟩, ⟨.polynomial 43, [16, 89, 84], ⟨235, true, (376019/1000000)⟩⟩, ⟨.polynomial 44, [92, 88, 10], ⟨239, true, (304583/1000000)⟩⟩]
def state61 : List Endpoint := [⟨239, true, (304583/1000000)⟩, ⟨235, true, (376019/1000000)⟩, ⟨58, true, (481031/1000000)⟩, ⟨49, true, (206601/500000)⟩, ⟨39, true, (86217/250000)⟩, ⟨38, true, (43283/125000)⟩, ⟨379, true, (188427/1000000)⟩, ⟨79, true, (224663/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [23, 91, 83], ⟨245, true, (339419/1000000)⟩⟩, ⟨.polynomial 82, [92, 10, 78], ⟨258, true, (193371/500000)⟩⟩, ⟨.polynomial 47, [30, 92, 57], ⟨127, true, (37741/100000)⟩⟩, ⟨.polynomial 51, [83, 49, 11], ⟨148, true, (41413/125000)⟩⟩, ⟨.polynomial 93, [50, 26, 80], ⟨489, true, (154923/500000)⟩⟩, ⟨.polynomial 55, [6, 72], ⟨234, true, (140799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 22, 100, 104, 43, 47, 2], ⟨146, true, (52861/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [82, 23, 101, 105, 10, 47, 2], ⟨469, true, (206043/500000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (206043/500000)⟩, ⟨146, true, (52861/125000)⟩, ⟨234, true, (140799/1000000)⟩, ⟨489, true, (154923/500000)⟩, ⟨148, true, (41413/125000)⟩, ⟨127, true, (37741/100000)⟩, ⟨258, true, (193371/500000)⟩, ⟨245, true, (339419/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 24, 102, 106, 58, 5, 16], ⟨167, true, (19219/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [84, 25, 103, 107, 16, 43, 85], ⟨679, true, (176167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [83, 43, 40, 107, 15, 37], ⟨368, true, (160823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 44, 41, 108, 106, 30, 90], ⟨169, true, (106113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [85, 98, 33, 56, 112, 13], ⟨237, true, (2971/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [85, 2, 107, 110, 55, 15], ⟨56, true, (112069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [86, 3, 108, 111, 87, 41], ⟨356, false, (50123/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 4, 109, 112, 111, 25, 61], ⟨467, true, (28223/250000)⟩⟩]
def state63 : List Endpoint := [⟨467, true, (28223/250000)⟩, ⟨356, false, (50123/100000)⟩, ⟨56, true, (112069/500000)⟩, ⟨237, true, (2971/15625)⟩, ⟨169, true, (106113/1000000)⟩, ⟨368, true, (160823/1000000)⟩, ⟨679, true, (176167/1000000)⟩, ⟨167, true, (19219/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [87, 99, 37, 112, 110, 65, 47], ⟨678, true, (146221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [87, 97, 67, 113, 22, 105, 43], ⟨378, true, (6179/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [84, 11, 46, 47, 84], ⟨126, false, (61203/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [85, 12, 47, 48, 54, 100, 98], ⟨569, true, (133727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [86, 100, 17, 43, 60, 37], ⟨479, true, (19109/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [87, 101, 18, 44, 56, 102, 100], ⟨579, true, (26273/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [87, 14, 111, 51, 121, 59, 117], ⟨16, true, (12679/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [88, 15, 112, 52, 64, 43], ⟨126, true, (2353/25000)⟩⟩]
def state64 : List Endpoint := [⟨126, true, (2353/25000)⟩, ⟨16, true, (12679/100000)⟩, ⟨579, true, (26273/200000)⟩, ⟨479, true, (19109/200000)⟩, ⟨569, true, (133727/500000)⟩, ⟨126, false, (61203/200000)⟩, ⟨378, true, (6179/40000)⟩, ⟨678, true, (146221/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨126, true, (2353/25000)⟩, ⟨16, true, (12679/100000)⟩, ⟨579, true, (26273/200000)⟩, ⟨479, true, (19109/200000)⟩, ⟨569, true, (133727/500000)⟩, ⟨126, false, (61203/200000)⟩, ⟨378, true, (6179/40000)⟩, ⟨678, true, (146221/1000000)⟩, ⟨467, true, (28223/250000)⟩, ⟨356, false, (50123/100000)⟩, ⟨56, true, (112069/500000)⟩, ⟨237, true, (2971/15625)⟩, ⟨169, true, (106113/1000000)⟩, ⟨368, true, (160823/1000000)⟩, ⟨679, true, (176167/1000000)⟩, ⟨167, true, (19219/100000)⟩, ⟨234, true, (140799/1000000)⟩, ⟨489, true, (154923/500000)⟩, ⟨148, true, (41413/125000)⟩, ⟨258, true, (193371/500000)⟩, ⟨245, true, (339419/1000000)⟩, ⟨239, true, (304583/1000000)⟩, ⟨39, true, (86217/250000)⟩, ⟨38, true, (43283/125000)⟩, ⟨379, true, (188427/1000000)⟩, ⟨178, true, (116997/1000000)⟩, ⟨369, true, (118583/1000000)⟩, ⟨78, true, (212893/1000000)⟩, ⟨345, true, (166717/1000000)⟩, ⟨69, true, (26657/200000)⟩, ⟨46, true, (69779/500000)⟩, ⟨149, true, (53767/500000)⟩, ⟨139, true, (142597/1000000)⟩, ⟨129, true, (55329/500000)⟩, ⟨247, true, (153419/1000000)⟩, ⟨248, true, (137983/1000000)⟩, ⟨356, true, (14031/40000)⟩, ⟨279, true, (360901/1000000)⟩, ⟨14, true, (407541/1000000)⟩, ⟨249, true, (71263/100000)⟩, ⟨124, true, (71263/100000)⟩, ⟨35, true, (180163/250000)⟩, ⟨367, true, (6591/40000)⟩, ⟨127, false, (619781/1000000)⟩, ⟨478, true, (121307/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 24, 28, 29, 30, 32, 35, 36, 37, 38, 39, 41, 43, 44, 47, 48, 57, 58, 61, 64, 65, 66, 67, 69, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 3, 37, 34, 86, 38, 82], ⟨17, true, (3502/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [51, 5, 77, 80, 21, 40], ⟨246, true, (68707/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [52, 6, 78, 81, 55, 73, 33], ⟨146, false, (607151/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [46, 18, 80, 3, 38, 21, 47], ⟨468, true, (39497/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 69, 46, 77, 45, 14], ⟨57, true, (175299/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 70, 47, 78, 28, 60, 86], ⟨78, false, (410873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [15, 71, 48, 79, 38, 72, 18], ⟨179, true, (20927/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [53, 9, 31, 80, 82, 76, 24], ⟨478, true, (121323/1000000)⟩⟩]
def state65 : List Endpoint := [⟨478, true, (121323/1000000)⟩, ⟨179, true, (20927/200000)⟩, ⟨78, false, (410873/1000000)⟩, ⟨57, true, (175299/1000000)⟩, ⟨468, true, (39497/250000)⟩, ⟨146, false, (607151/1000000)⟩, ⟨246, true, (68707/500000)⟩, ⟨17, true, (3502/15625)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 23, 16, 75, 48, 6], ⟨247, true, (9597/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 24, 17, 76, 62, 14], ⟨127, false, (38713/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 73, 12, 74, 51, 33, 32], ⟨37, true, (406569/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [56, 74, 13, 75, 21, 92, 40], ⟨67, true, (120999/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 75, 14, 76, 48, 25, 38], ⟨367, true, (83127/500000)⟩⟩, ⟨.polynomial 57, [1, 78], ⟨35, true, (720849/1000000)⟩⟩, ⟨.polynomial 58, [91, 22], ⟨124, true, (356371/500000)⟩⟩, ⟨.polynomial 59, [92, 23], ⟨249, true, (356371/500000)⟩⟩]
def state66 : List Endpoint := [⟨249, true, (356371/500000)⟩, ⟨124, true, (356371/500000)⟩, ⟨35, true, (720849/1000000)⟩, ⟨367, true, (83127/500000)⟩, ⟨67, true, (120999/1000000)⟩, ⟨37, true, (406569/1000000)⟩, ⟨127, false, (38713/62500)⟩, ⟨247, true, (9597/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 60, [101, 46, 14], ⟨24, true, (92493/250000)⟩⟩, ⟨.polynomial 84, [102, 5, 94], ⟨27, true, (306999/1000000)⟩⟩, ⟨.polynomial 85, [78, 7, 91], ⟨57, false, (69349/200000)⟩⟩, ⟨.polynomial 62, [103, 20, 91], ⟨13, true, (31279/100000)⟩⟩, ⟨.polynomial 0, [104, 101, 33], ⟨38, true, (346823/1000000)⟩⟩, ⟨.polynomial 63, [104, 20, 88], ⟨14, true, (25633/62500)⟩⟩, ⟨.polynomial 86, [17, 49, 86], ⟨58, true, (60149/125000)⟩⟩, ⟨.polynomial 64, [34, 101, 96], ⟨235, true, (23509/62500)⟩⟩]
def state67 : List Endpoint := [⟨235, true, (23509/62500)⟩, ⟨58, true, (60149/125000)⟩, ⟨14, true, (25633/62500)⟩, ⟨38, true, (346823/1000000)⟩, ⟨13, true, (31279/100000)⟩, ⟨57, false, (69349/200000)⟩, ⟨27, true, (306999/1000000)⟩, ⟨24, true, (92493/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 1, [15, 102, 94], ⟨245, true, (10611/31250)⟩⟩, ⟨.polynomial 66, [104, 101, 29], ⟨259, true, (226727/500000)⟩⟩, ⟨.polynomial 68, [103, 102, 40], ⟨279, true, (362167/1000000)⟩⟩, ⟨.polynomial 69, [100, 14, 92], ⟨356, true, (176127/500000)⟩⟩, ⟨.polynomial 70, [95, 20, 53], ⟨148, true, (8283/25000)⟩⟩, ⟨.polynomial 71, [21, 32, 92], ⟨489, true, (77467/250000)⟩⟩, ⟨.polynomial 72, [95, 94, 37], ⟨568, true, (332221/1000000)⟩⟩, ⟨.polynomial 2, [17, 112, 115, 8, 90], ⟨56, true, (44841/200000)⟩⟩]
def state68 : List Endpoint := [⟨56, true, (44841/200000)⟩, ⟨568, true, (332221/1000000)⟩, ⟨489, true, (77467/250000)⟩, ⟨148, true, (8283/25000)⟩, ⟨356, true, (176127/500000)⟩, ⟨279, true, (362167/1000000)⟩, ⟨259, true, (226727/500000)⟩, ⟨245, true, (10611/31250)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨56, true, (44841/200000)⟩, ⟨568, true, (332221/1000000)⟩, ⟨489, true, (77467/250000)⟩, ⟨148, true, (8283/25000)⟩, ⟨356, true, (176127/500000)⟩, ⟨279, true, (362167/1000000)⟩, ⟨259, true, (226727/500000)⟩, ⟨245, true, (10611/31250)⟩, ⟨235, true, (23509/62500)⟩, ⟨14, true, (25633/62500)⟩, ⟨38, true, (346823/1000000)⟩, ⟨13, true, (31279/100000)⟩, ⟨57, false, (69349/200000)⟩, ⟨27, true, (306999/1000000)⟩, ⟨24, true, (92493/250000)⟩, ⟨249, true, (356371/500000)⟩, ⟨124, true, (356371/500000)⟩, ⟨35, true, (720849/1000000)⟩, ⟨367, true, (83127/500000)⟩, ⟨37, true, (406569/1000000)⟩, ⟨127, false, (38713/62500)⟩, ⟨478, true, (121323/1000000)⟩, ⟨179, true, (20927/200000)⟩, ⟨78, false, (410873/1000000)⟩, ⟨468, true, (39497/250000)⟩, ⟨146, false, (607151/1000000)⟩, ⟨17, true, (3502/15625)⟩, ⟨16, true, (12679/100000)⟩, ⟨579, true, (26273/200000)⟩, ⟨378, true, (6179/40000)⟩, ⟨467, true, (28223/250000)⟩, ⟨356, false, (50123/100000)⟩, ⟨169, true, (106113/1000000)⟩, ⟨167, true, (19219/100000)⟩, ⟨234, true, (140799/1000000)⟩, ⟨258, true, (193371/500000)⟩, ⟨239, true, (304583/1000000)⟩, ⟨345, true, (166717/1000000)⟩, ⟨149, true, (53767/500000)⟩, ⟨129, true, (55329/500000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨134, false, (427805802481/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 31, 33, 34, 38, 40, 41, 44, 47, 48, 51, 53, 60, 63, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 3, [7, 71, 15, 74, 45], ⟨246, true, (68723/500000)⟩⟩, ⟨.polynomial 87, [17, 72, 0, 40, 48], ⟨126, true, (94137/1000000)⟩⟩, ⟨.polynomial 4, [19, 72, 12, 39, 58], ⟨358, true, (31701/200000)⟩⟩, ⟨.polynomial 5, [14, 0, 13, 72, 58], ⟨138, true, (297127/1000000)⟩⟩, ⟨.polynomial 95, [83, 1, 14, 8, 59], ⟨368, true, (40443/250000)⟩⟩, ⟨.polynomial 9, [39, 7, 20, 75, 47], ⟨248, true, (6917/50000)⟩⟩, ⟨.polynomial 88, [22, 36, 5, 68, 31], ⟨247, true, (76789/500000)⟩⟩, ⟨.polynomial 89, [0, 45, 22, 69, 55], ⟨479, true, (95577/1000000)⟩⟩]
def state69 : List Endpoint := [⟨479, true, (95577/1000000)⟩, ⟨247, true, (76789/500000)⟩, ⟨248, true, (6917/50000)⟩, ⟨368, true, (40443/250000)⟩, ⟨138, true, (297127/1000000)⟩, ⟨358, true, (31701/200000)⟩, ⟨126, true, (94137/1000000)⟩, ⟨246, true, (68723/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 74, [25, 68, 8, 76, 39], ⟨57, true, (43837/250000)⟩⟩, ⟨.polynomial 11, [90, 47, 86, 25, 61], ⟨129, true, (110677/1000000)⟩⟩, ⟨.polynomial 13, [21, 71, 87, 79, 61], ⟨139, true, (142671/1000000)⟩⟩, ⟨.polynomial 90, [24, 79, 30, 84, 23], ⟨237, true, (38277/200000)⟩⟩, ⟨.polynomial 15, [27, 73, 2, 75, 57], ⟨149, true, (107551/1000000)⟩⟩, ⟨.polynomial 75, [87, 23, 14, 95, 48, 92, 68], ⟨268, true, (117117/1000000)⟩⟩, ⟨.polynomial 20, [30, 90, 17, 94, 8, 41, 58], ⟨46, true, (139729/1000000)⟩⟩, ⟨.polynomial 21, [2, 95, 5, 0, 30, 42, 63], ⟨69, true, (133711/1000000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (133711/1000000)⟩, ⟨46, true, (139729/1000000)⟩, ⟨268, true, (117117/1000000)⟩, ⟨149, true, (107551/1000000)⟩, ⟨237, true, (38277/200000)⟩, ⟨139, true, (142671/1000000)⟩, ⟨129, true, (110677/1000000)⟩, ⟨57, true, (43837/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 91, [80, 35, 13, 94, 86, 7, 39], ⟨345, true, (20949/125000)⟩⟩, ⟨.polynomial 76, [20, 36, 13, 95, 87, 43, 60], ⟨78, true, (214093/1000000)⟩⟩, ⟨.polynomial 97, [85, 24, 50, 26, 7, 92, 64], ⟨369, true, (29821/250000)⟩⟩, ⟨.polynomial 31, [36, 40, 16, 97, 29, 84, 69], ⟨347, true, (34347/200000)⟩⟩, ⟨.polynomial 77, [54, 78, 35, 49, 56, 41, 62], ⟨278, true, (100783/500000)⟩⟩, ⟨.polynomial 92, [37, 79, 8, 0, 11, 42, 68], ⟨178, true, (366/3125)⟩⟩, ⟨.polynomial 78, [36, 44, 31, 27, 103, 14, 70], ⟨79, true, (226403/1000000)⟩⟩, ⟨.polynomial 35, [40, 81, 20, 0, 33, 51, 73], ⟨379, true, (189661/1000000)⟩⟩]
def state71 : List Endpoint := [⟨379, true, (189661/1000000)⟩, ⟨79, true, (226403/1000000)⟩, ⟨178, true, (366/3125)⟩, ⟨278, true, (100783/500000)⟩, ⟨347, true, (34347/200000)⟩, ⟨369, true, (29821/250000)⟩, ⟨78, true, (214093/1000000)⟩, ⟨345, true, (20949/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 39, [103, 100, 19], ⟨38, true, (86943/250000)⟩⟩, ⟨.polynomial 40, [104, 9, 6], ⟨39, true, (69199/200000)⟩⟩, ⟨.polynomial 98, [104, 17, 91], ⟨45, true, (90337/250000)⟩⟩, ⟨.polynomial 42, [105, 4, 19], ⟨49, true, (20749/50000)⟩⟩, ⟨.polynomial 81, [19, 10, 87], ⟨58, true, (482441/1000000)⟩⟩, ⟨.polynomial 43, [17, 102, 97], ⟨235, true, (75477/200000)⟩⟩, ⟨.polynomial 44, [105, 101, 11], ⟨239, true, (76321/250000)⟩⟩, ⟨.polynomial 45, [24, 104, 96], ⟨245, true, (169789/500000)⟩⟩]
def state72 : List Endpoint := [⟨245, true, (169789/500000)⟩, ⟨239, true, (76321/250000)⟩, ⟨235, true, (75477/200000)⟩, ⟨58, true, (482441/1000000)⟩, ⟨49, true, (20749/50000)⟩, ⟨45, true, (90337/250000)⟩, ⟨39, true, (69199/200000)⟩, ⟨38, true, (86943/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 82, [105, 11, 91], ⟨258, true, (193783/500000)⟩⟩, ⟨.polynomial 47, [31, 105, 66], ⟨127, true, (379327/1000000)⟩⟩, ⟨.polynomial 51, [96, 55, 12], ⟨148, true, (331443/1000000)⟩⟩, ⟨.polynomial 93, [56, 27, 93], ⟨489, true, (3099/10000)⟩⟩, ⟨.polynomial 55, [6, 85], ⟨234, true, (141311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 23, 113, 117, 46, 53, 2], ⟨146, true, (52959/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [95, 24, 114, 118, 10, 53, 2], ⟨469, true, (412647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [96, 25, 115, 119, 65, 5, 17], ⟨167, true, (193333/1000000)⟩⟩]
def state73 : List Endpoint := [⟨167, true, (193333/1000000)⟩, ⟨469, true, (412647/1000000)⟩, ⟨146, true, (52959/125000)⟩, ⟨234, true, (141311/1000000)⟩, ⟨489, true, (3099/10000)⟩, ⟨148, true, (331443/1000000)⟩, ⟨127, true, (379327/1000000)⟩, ⟨258, true, (193783/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [97, 26, 116, 120, 17, 45, 98], ⟨679, true, (176931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [96, 45, 41, 120, 97, 14], ⟨46, false, (333593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [97, 46, 42, 121, 17, 39], ⟨368, true, (162167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [98, 47, 43, 122, 120, 32, 104], ⟨169, true, (53079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [99, 112, 35, 63, 126, 14], ⟨237, true, (38303/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [99, 2, 121, 124, 62, 16], ⟨56, true, (112219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [100, 3, 122, 125, 101, 43], ⟨356, false, (6263/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [101, 4, 123, 126, 125, 27, 68], ⟨467, true, (14121/125000)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (14121/125000)⟩, ⟨356, false, (6263/12500)⟩, ⟨56, true, (112219/500000)⟩, ⟨237, true, (38303/200000)⟩, ⟨169, true, (53079/500000)⟩, ⟨368, true, (162167/1000000)⟩, ⟨46, false, (333593/1000000)⟩, ⟨679, true, (176931/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨467, true, (14121/125000)⟩, ⟨356, false, (6263/12500)⟩, ⟨56, true, (112219/500000)⟩, ⟨237, true, (38303/200000)⟩, ⟨169, true, (53079/500000)⟩, ⟨368, true, (162167/1000000)⟩, ⟨46, false, (333593/1000000)⟩, ⟨679, true, (176931/1000000)⟩, ⟨167, true, (193333/1000000)⟩, ⟨469, true, (412647/1000000)⟩, ⟨146, true, (52959/125000)⟩, ⟨234, true, (141311/1000000)⟩, ⟨489, true, (3099/10000)⟩, ⟨148, true, (331443/1000000)⟩, ⟨127, true, (379327/1000000)⟩, ⟨258, true, (193783/500000)⟩, ⟨245, true, (169789/500000)⟩, ⟨239, true, (76321/250000)⟩, ⟨39, true, (69199/200000)⟩, ⟨38, true, (86943/250000)⟩, ⟨379, true, (189661/1000000)⟩, ⟨79, true, (226403/1000000)⟩, ⟨178, true, (366/3125)⟩, ⟨347, true, (34347/200000)⟩, ⟨369, true, (29821/250000)⟩, ⟨78, true, (214093/1000000)⟩, ⟨345, true, (20949/125000)⟩, ⟨69, true, (133711/1000000)⟩, ⟨46, true, (139729/1000000)⟩, ⟨149, true, (107551/1000000)⟩, ⟨139, true, (142671/1000000)⟩, ⟨129, true, (110677/1000000)⟩, ⟨57, true, (43837/250000)⟩, ⟨247, true, (76789/500000)⟩, ⟨248, true, (6917/50000)⟩, ⟨138, true, (297127/1000000)⟩, ⟨126, true, (94137/1000000)⟩, ⟨246, true, (68723/500000)⟩, ⟨568, true, (332221/1000000)⟩, ⟨356, true, (176127/500000)⟩, ⟨279, true, (362167/1000000)⟩, ⟨259, true, (226727/500000)⟩, ⟨14, true, (25633/62500)⟩, ⟨249, true, (356371/500000)⟩, ⟨124, true, (356371/500000)⟩, ⟨35, true, (720849/1000000)⟩, ⟨367, true, (83127/500000)⟩, ⟨127, false, (38713/62500)⟩, ⟨478, true, (121323/1000000)⟩, ⟨468, true, (39497/250000)⟩, ⟨17, true, (3502/15625)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 41, 42, 44, 46, 47, 49, 52, 53, 54, 57, 63, 64, 65, 66, 68, 69, 72, 74, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [63, 75, 32, 88, 86, 49, 38], ⟨678, true, (146361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 73, 51, 89, 20, 81, 36], ⟨378, true, (77459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 12, 38, 39, 43, 75, 73], ⟨569, true, (269281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [61, 75, 17, 36, 46, 32], ⟨479, true, (4779/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 76, 18, 37, 45, 77, 75], ⟨579, true, (26339/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 14, 86, 42, 96, 47, 92], ⟨16, true, (31767/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [63, 15, 87, 43, 50, 37], ⟨126, true, (4707/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 3, 47, 40, 98, 49, 94], ⟨17, true, (225671/1000000)⟩⟩]
def state75 : List Endpoint := [⟨17, true, (225671/1000000)⟩, ⟨126, true, (4707/50000)⟩, ⟨16, true, (31767/250000)⟩, ⟨579, true, (26339/200000)⟩, ⟨479, true, (4779/50000)⟩, ⟨569, true, (269281/1000000)⟩, ⟨378, true, (77459/500000)⟩, ⟨678, true, (146361/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [63, 5, 89, 92, 24, 51], ⟨246, true, (137449/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [64, 6, 90, 93, 67, 85, 38], ⟨146, false, (607149/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [57, 18, 92, 3, 44, 23, 58], ⟨468, true, (79091/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 81, 57, 89, 56, 13], ⟨57, true, (87729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 82, 58, 90, 31, 72, 98], ⟨78, false, (102613/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [14, 83, 59, 91, 43, 84, 17], ⟨179, true, (104661/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [66, 9, 34, 92, 94, 88, 26], ⟨478, true, (12133/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 23, 15, 87, 59, 6], ⟨247, true, (38417/250000)⟩⟩]
def state76 : List Endpoint := [⟨247, true, (38417/250000)⟩, ⟨478, true, (12133/100000)⟩, ⟨179, true, (104661/1000000)⟩, ⟨78, false, (102613/250000)⟩, ⟨57, true, (87729/500000)⟩, ⟨468, true, (79091/500000)⟩, ⟨146, false, (607149/1000000)⟩, ⟨246, true, (137449/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 84, 11, 85, 61, 35, 34], ⟨37, true, (407633/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [68, 85, 12, 86, 19, 103, 44], ⟨67, true, (60559/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 86, 13, 87, 57, 23, 42], ⟨367, true, (33451/200000)⟩⟩, ⟨.polynomial 57, [1, 89], ⟨35, true, (90121/125000)⟩⟩, ⟨.polynomial 58, [102, 20], ⟨124, true, (356409/500000)⟩⟩, ⟨.polynomial 59, [103, 21], ⟨249, true, (356409/500000)⟩⟩, ⟨.polynomial 60, [112, 50, 13], ⟨24, true, (185089/500000)⟩⟩, ⟨.polynomial 84, [113, 5, 105], ⟨27, true, (153559/500000)⟩⟩]
def state77 : List Endpoint := [⟨27, true, (153559/500000)⟩, ⟨24, true, (185089/500000)⟩, ⟨249, true, (356409/500000)⟩, ⟨124, true, (356409/500000)⟩, ⟨35, true, (90121/125000)⟩, ⟨367, true, (33451/200000)⟩, ⟨67, true, (60559/500000)⟩, ⟨37, true, (407633/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨27, true, (153559/500000)⟩, ⟨24, true, (185089/500000)⟩, ⟨249, true, (356409/500000)⟩, ⟨124, true, (356409/500000)⟩, ⟨35, true, (90121/125000)⟩, ⟨367, true, (33451/200000)⟩, ⟨37, true, (407633/1000000)⟩, ⟨247, true, (38417/250000)⟩, ⟨478, true, (12133/100000)⟩, ⟨179, true, (104661/1000000)⟩, ⟨78, false, (102613/250000)⟩, ⟨57, true, (87729/500000)⟩, ⟨468, true, (79091/500000)⟩, ⟨146, false, (607149/1000000)⟩, ⟨17, true, (225671/1000000)⟩, ⟨16, true, (31767/250000)⟩, ⟨579, true, (26339/200000)⟩, ⟨479, true, (4779/50000)⟩, ⟨569, true, (269281/1000000)⟩, ⟨378, true, (77459/500000)⟩, ⟨678, true, (146361/1000000)⟩, ⟨467, true, (14121/125000)⟩, ⟨356, false, (6263/12500)⟩, ⟨237, true, (38303/200000)⟩, ⟨169, true, (53079/500000)⟩, ⟨368, true, (162167/1000000)⟩, ⟨46, false, (333593/1000000)⟩, ⟨679, true, (176931/1000000)⟩, ⟨167, true, (193333/1000000)⟩, ⟨234, true, (141311/1000000)⟩, ⟨258, true, (193783/500000)⟩, ⟨239, true, (76321/250000)⟩, ⟨379, true, (189661/1000000)⟩, ⟨79, true, (226403/1000000)⟩, ⟨178, true, (366/3125)⟩, ⟨347, true, (34347/200000)⟩, ⟨78, true, (214093/1000000)⟩, ⟨345, true, (20949/125000)⟩, ⟨149, true, (107551/1000000)⟩, ⟨129, true, (110677/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 39, 41, 44, 45, 46, 47, 49, 50, 53, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 85, [54, 6, 67], ⟨57, false, (345681/1000000)⟩⟩, ⟨.polynomial 62, [79, 16, 67], ⟨13, true, (78267/250000)⟩⟩, ⟨.polynomial 0, [80, 77, 27], ⟨38, true, (348167/1000000)⟩⟩, ⟨.polynomial 63, [80, 17, 64], ⟨14, true, (411671/1000000)⟩⟩, ⟨.polynomial 86, [15, 40, 62], ⟨58, true, (482551/1000000)⟩⟩, ⟨.polynomial 64, [28, 77, 72], ⟨235, true, (75503/200000)⟩⟩, ⟨.polynomial 1, [13, 78, 70], ⟨245, true, (84917/250000)⟩⟩, ⟨.polynomial 66, [80, 77, 25], ⟨259, true, (455281/1000000)⟩⟩]
def state78 : List Endpoint := [⟨259, true, (455281/1000000)⟩, ⟨245, true, (84917/250000)⟩, ⟨235, true, (75503/200000)⟩, ⟨58, true, (482551/1000000)⟩, ⟨14, true, (411671/1000000)⟩, ⟨38, true, (348167/1000000)⟩, ⟨13, true, (78267/250000)⟩, ⟨57, false, (345681/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 68, [79, 78, 35], ⟨279, true, (362931/1000000)⟩⟩, ⟨.polynomial 99, [44, 41, 26], ⟨349, true, (28561/62500)⟩⟩, ⟨.polynomial 69, [77, 15, 69], ⟨356, true, (70651/200000)⟩⟩, ⟨.polynomial 70, [72, 19, 45], ⟨148, true, (6629/20000)⟩⟩, ⟨.polynomial 71, [20, 29, 69], ⟨489, true, (30991/100000)⟩⟩, ⟨.polynomial 72, [72, 71, 33], ⟨568, true, (332361/1000000)⟩⟩, ⟨.polynomial 2, [18, 89, 92, 9, 67], ⟨56, true, (1403/6250)⟩⟩, ⟨.polynomial 3, [8, 85, 17, 88, 59], ⟨246, true, (137471/1000000)⟩⟩]
def state79 : List Endpoint := [⟨246, true, (137471/1000000)⟩, ⟨56, true, (1403/6250)⟩, ⟨568, true, (332361/1000000)⟩, ⟨489, true, (30991/100000)⟩, ⟨148, true, (6629/20000)⟩, ⟨356, true, (70651/200000)⟩, ⟨349, true, (28561/62500)⟩, ⟨279, true, (362931/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 87, [19, 86, 0, 55, 62], ⟨126, true, (94151/1000000)⟩⟩, ⟨.polynomial 4, [21, 86, 14, 54, 72], ⟨358, true, (15919/100000)⟩⟩, ⟨.polynomial 5, [16, 0, 15, 86, 72], ⟨138, true, (298357/1000000)⟩⟩, ⟨.polynomial 95, [97, 1, 16, 8, 73], ⟨368, true, (162819/1000000)⟩⟩, ⟨.polynomial 9, [49, 7, 22, 89, 62], ⟨248, true, (34639/250000)⟩⟩, ⟨.polynomial 88, [24, 42, 5, 82, 34], ⟨247, true, (76843/500000)⟩⟩, ⟨.polynomial 89, [0, 60, 24, 83, 69], ⟨479, true, (47801/500000)⟩⟩, ⟨.polynomial 74, [27, 82, 8, 90, 45], ⟨57, true, (2742/15625)⟩⟩]
def state80 : List Endpoint := [⟨57, true, (2742/15625)⟩, ⟨479, true, (47801/500000)⟩, ⟨247, true, (76843/500000)⟩, ⟨248, true, (34639/250000)⟩, ⟨368, true, (162819/1000000)⟩, ⟨138, true, (298357/1000000)⟩, ⟨358, true, (15919/100000)⟩, ⟨126, true, (94151/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 11, [104, 62, 100, 27, 75], ⟨129, true, (11069/100000)⟩⟩, ⟨.polynomial 13, [23, 85, 101, 93, 75], ⟨139, true, (28543/200000)⟩⟩, ⟨.polynomial 90, [26, 93, 32, 98, 25], ⟨237, true, (48073/250000)⟩⟩, ⟨.polynomial 15, [29, 87, 2, 89, 71], ⟨149, true, (53781/500000)⟩⟩, ⟨.polynomial 75, [101, 25, 14, 109, 58, 106, 82], ⟨268, true, (117371/1000000)⟩⟩, ⟨.polynomial 20, [32, 104, 17, 108, 8, 44, 72], ⟨46, true, (139833/1000000)⟩⟩, ⟨.polynomial 21, [2, 109, 5, 0, 32, 45, 77], ⟨69, true, (8373/62500)⟩⟩, ⟨.polynomial 100, [100, 0, 18, 109, 21, 106, 57], ⟨389, true, (125571/500000)⟩⟩]
def state81 : List Endpoint := [⟨389, true, (125571/500000)⟩, ⟨69, true, (8373/62500)⟩, ⟨46, true, (139833/1000000)⟩, ⟨268, true, (117371/1000000)⟩, ⟨149, true, (53781/500000)⟩, ⟨237, true, (48073/250000)⟩, ⟨139, true, (28543/200000)⟩, ⟨129, true, (11069/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 91, [95, 38, 14, 109, 101, 8, 42], ⟨345, true, (2628/15625)⟩⟩, ⟨.polynomial 101, [102, 66, 20, 39, 1, 110, 75], ⟨78, true, (107449/500000)⟩⟩, ⟨.polynomial 97, [100, 26, 58, 28, 8, 107, 79], ⟨369, true, (23941/200000)⟩⟩, ⟨.polynomial 31, [39, 43, 17, 112, 32, 99, 84], ⟨347, true, (43/250)⟩⟩, ⟨.polynomial 77, [65, 93, 38, 55, 67, 44, 78], ⟨278, true, (202147/1000000)⟩⟩, ⟨.polynomial 92, [40, 94, 9, 0, 12, 45, 83], ⟨178, true, (58603/500000)⟩⟩, ⟨.polynomial 78, [39, 47, 34, 29, 118, 15, 85], ⟨79, true, (4549/20000)⟩⟩, ⟨.polynomial 35, [43, 96, 21, 0, 36, 55, 88], ⟨379, true, (95229/500000)⟩⟩]
def state82 : List Endpoint := [⟨379, true, (95229/500000)⟩, ⟨79, true, (4549/20000)⟩, ⟨178, true, (58603/500000)⟩, ⟨278, true, (202147/1000000)⟩, ⟨347, true, (43/250)⟩, ⟨369, true, (23941/200000)⟩, ⟨78, true, (107449/500000)⟩, ⟨345, true, (2628/15625)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨379, true, (95229/500000)⟩, ⟨79, true, (4549/20000)⟩, ⟨178, true, (58603/500000)⟩, ⟨278, true, (202147/1000000)⟩, ⟨347, true, (43/250)⟩, ⟨369, true, (23941/200000)⟩, ⟨78, true, (107449/500000)⟩, ⟨345, true, (2628/15625)⟩, ⟨69, true, (8373/62500)⟩, ⟨46, true, (139833/1000000)⟩, ⟨268, true, (117371/1000000)⟩, ⟨149, true, (53781/500000)⟩, ⟨237, true, (48073/250000)⟩, ⟨139, true, (28543/200000)⟩, ⟨129, true, (11069/100000)⟩, ⟨57, true, (2742/15625)⟩, ⟨479, true, (47801/500000)⟩, ⟨247, true, (76843/500000)⟩, ⟨368, true, (162819/1000000)⟩, ⟨138, true, (298357/1000000)⟩, ⟨358, true, (15919/100000)⟩, ⟨126, true, (94151/1000000)⟩, ⟨246, true, (137471/1000000)⟩, ⟨56, true, (1403/6250)⟩, ⟨568, true, (332361/1000000)⟩, ⟨356, true, (70651/200000)⟩, ⟨279, true, (362931/1000000)⟩, ⟨259, true, (455281/1000000)⟩, ⟨14, true, (411671/1000000)⟩, ⟨249, true, (356409/500000)⟩, ⟨124, true, (356409/500000)⟩, ⟨35, true, (90121/125000)⟩, ⟨367, true, (33451/200000)⟩, ⟨37, true, (407633/1000000)⟩, ⟨478, true, (12133/100000)⟩, ⟨468, true, (79091/500000)⟩, ⟨17, true, (225671/1000000)⟩, ⟨167, true, (193333/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨45, false, (315238738199/500000000000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 36, 42, 43, 44, 45, 46, 48, 52, 54, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 39, [76, 73, 18], ⟨38, true, (348819/1000000)⟩⟩, ⟨.polynomial 40, [77, 9, 6], ⟨39, true, (346673/1000000)⟩⟩, ⟨.polynomial 98, [77, 17, 64], ⟨45, true, (22593/62500)⟩⟩, ⟨.polynomial 42, [78, 4, 19], ⟨49, true, (104013/250000)⟩⟩, ⟨.polynomial 81, [19, 10, 60], ⟨58, true, (241693/500000)⟩⟩, ⟨.polynomial 43, [17, 75, 70], ⟨235, true, (94573/250000)⟩⟩, ⟨.polynomial 44, [78, 74, 11], ⟨239, true, (61141/200000)⟩⟩, ⟨.polynomial 45, [24, 77, 69], ⟨245, true, (169843/500000)⟩⟩]
def state83 : List Endpoint := [⟨245, true, (169843/500000)⟩, ⟨239, true, (61141/200000)⟩, ⟨235, true, (94573/250000)⟩, ⟨58, true, (241693/500000)⟩, ⟨49, true, (104013/250000)⟩, ⟨45, true, (22593/62500)⟩, ⟨39, true, (346673/1000000)⟩, ⟨38, true, (348819/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 82, [78, 11, 64], ⟨258, true, (388147/1000000)⟩⟩, ⟨.polynomial 47, [30, 78, 46], ⟨127, true, (95121/250000)⟩⟩, ⟨.polynomial 51, [69, 44, 12], ⟨148, true, (20721/62500)⟩⟩, ⟨.polynomial 93, [45, 27, 66], ⟨489, true, (77483/250000)⟩⟩, ⟨.polynomial 55, [6, 58], ⟨234, true, (141651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 23, 86, 90, 41, 43, 2], ⟨146, true, (84831/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [68, 24, 87, 91, 10, 43, 2], ⟨469, true, (206497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 25, 88, 92, 51, 5, 17], ⟨167, true, (194033/1000000)⟩⟩]
def state84 : List Endpoint := [⟨167, true, (194033/1000000)⟩, ⟨469, true, (206497/500000)⟩, ⟨146, true, (84831/200000)⟩, ⟨234, true, (141651/1000000)⟩, ⟨489, true, (77483/250000)⟩, ⟨148, true, (20721/62500)⟩, ⟨127, true, (95121/250000)⟩, ⟨258, true, (388147/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [70, 26, 89, 93, 17, 42, 71], ⟨679, true, (177401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [69, 42, 40, 93, 70, 14], ⟨46, false, (166323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [70, 43, 41, 94, 17, 38], ⟨368, true, (163091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 44, 42, 95, 93, 32, 77], ⟨169, true, (53093/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [72, 85, 35, 53, 99, 14], ⟨237, true, (96213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 2, 94, 97, 52, 16], ⟨56, true, (56159/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [73, 3, 95, 98, 74, 42], ⟨356, false, (500913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 4, 96, 99, 98, 27, 57], ⟨467, true, (113019/1000000)⟩⟩]
def state85 : List Endpoint := [⟨467, true, (113019/1000000)⟩, ⟨356, false, (500913/1000000)⟩, ⟨56, true, (56159/250000)⟩, ⟨237, true, (96213/500000)⟩, ⟨169, true, (53093/500000)⟩, ⟨368, true, (163091/1000000)⟩, ⟨46, false, (166323/500000)⟩, ⟨679, true, (177401/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 86, 39, 99, 97, 59, 48], ⟨678, true, (2929/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 84, 61, 100, 24, 92, 44], ⟨378, true, (6209/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 12, 47, 48, 53, 86, 84], ⟨569, true, (33797/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 86, 17, 44, 56, 38], ⟨479, true, (23901/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 87, 18, 45, 55, 88, 86], ⟨579, true, (131891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [73, 14, 97, 51, 107, 57, 103], ⟨16, true, (63617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [74, 2, 56, 47, 108, 58, 104], ⟨17, true, (226597/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [73, 4, 99, 102, 23, 60], ⟨246, true, (137473/1000000)⟩⟩]
def state86 : List Endpoint := [⟨246, true, (137473/1000000)⟩, ⟨17, true, (226597/1000000)⟩, ⟨16, true, (63617/500000)⟩, ⟨579, true, (131891/1000000)⟩, ⟨479, true, (23901/250000)⟩, ⟨569, true, (33797/125000)⟩, ⟨378, true, (6209/40000)⟩, ⟨678, true, (2929/20000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨246, true, (137473/1000000)⟩, ⟨17, true, (226597/1000000)⟩, ⟨16, true, (63617/500000)⟩, ⟨579, true, (131891/1000000)⟩, ⟨479, true, (23901/250000)⟩, ⟨569, true, (33797/125000)⟩, ⟨378, true, (6209/40000)⟩, ⟨678, true, (2929/20000)⟩, ⟨467, true, (113019/1000000)⟩, ⟨356, false, (500913/1000000)⟩, ⟨56, true, (56159/250000)⟩, ⟨237, true, (96213/500000)⟩, ⟨169, true, (53093/500000)⟩, ⟨368, true, (163091/1000000)⟩, ⟨46, false, (166323/500000)⟩, ⟨679, true, (177401/1000000)⟩, ⟨167, true, (194033/1000000)⟩, ⟨234, true, (141651/1000000)⟩, ⟨489, true, (77483/250000)⟩, ⟨258, true, (388147/1000000)⟩, ⟨239, true, (61141/200000)⟩, ⟨39, true, (346673/1000000)⟩, ⟨38, true, (348819/1000000)⟩, ⟨379, true, (95229/500000)⟩, ⟨79, true, (4549/20000)⟩, ⟨178, true, (58603/500000)⟩, ⟨347, true, (43/250)⟩, ⟨369, true, (23941/200000)⟩, ⟨78, true, (107449/500000)⟩, ⟨345, true, (2628/15625)⟩, ⟨69, true, (8373/62500)⟩, ⟨46, true, (139833/1000000)⟩, ⟨149, true, (53781/500000)⟩, ⟨139, true, (28543/200000)⟩, ⟨129, true, (11069/100000)⟩, ⟨356, true, (70651/200000)⟩, ⟨124, true, (356409/500000)⟩, ⟨35, true, (90121/125000)⟩, ⟨367, true, (33451/200000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 25, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 45, 46, 57, 62, 63, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [43, 5, 68, 71, 46, 63, 32], ⟨146, false, (607147/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 58, 39, 66, 38, 11], ⟨57, true, (175561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 59, 40, 67, 24, 50, 75], ⟨78, false, (410163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [12, 60, 41, 68, 36, 61, 15], ⟨179, true, (52339/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [44, 7, 27, 69, 71, 65, 22], ⟨478, true, (60667/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 21, 13, 64, 41, 5], ⟨247, true, (76873/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 61, 9, 62, 43, 28, 27], ⟨37, true, (204153/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [46, 62, 10, 63, 17, 80, 37], ⟨67, true, (15149/125000)⟩⟩]
def state87 : List Endpoint := [⟨67, true, (15149/125000)⟩, ⟨37, true, (204153/500000)⟩, ⟨247, true, (76873/500000)⟩, ⟨478, true, (60667/500000)⟩, ⟨179, true, (52339/500000)⟩, ⟨78, false, (410163/1000000)⟩, ⟨57, true, (175561/1000000)⟩, ⟨146, false, (607147/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 63, 11, 64, 43, 21, 35], ⟨367, true, (83951/500000)⟩⟩, ⟨.polynomial 57, [1, 66], ⟨35, true, (360521/500000)⟩⟩, ⟨.polynomial 58, [79, 18], ⟨124, true, (712869/1000000)⟩⟩, ⟨.polynomial 59, [80, 19], ⟨249, true, (712869/1000000)⟩⟩, ⟨.polynomial 60, [89, 43, 12], ⟨24, true, (185153/500000)⟩⟩, ⟨.polynomial 84, [90, 5, 82], ⟨27, true, (38399/125000)⟩⟩, ⟨.polynomial 85, [66, 7, 79], ⟨57, false, (21563/62500)⟩⟩, ⟨.polynomial 62, [91, 17, 79], ⟨13, true, (156617/500000)⟩⟩]
def state88 : List Endpoint := [⟨13, true, (156617/500000)⟩, ⟨57, false, (21563/62500)⟩, ⟨27, true, (38399/125000)⟩, ⟨24, true, (185153/500000)⟩, ⟨249, true, (712869/1000000)⟩, ⟨124, true, (712869/1000000)⟩, ⟨35, true, (360521/500000)⟩, ⟨367, true, (83951/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 0, [92, 89, 29], ⟨38, true, (349091/1000000)⟩⟩, ⟨.polynomial 63, [92, 18, 76], ⟨14, true, (412597/1000000)⟩⟩, ⟨.polynomial 86, [16, 46, 74], ⟨58, true, (483459/1000000)⟩⟩, ⟨.polynomial 64, [30, 89, 84], ⟨235, true, (189213/500000)⟩⟩, ⟨.polynomial 1, [14, 90, 82], ⟨245, true, (169873/500000)⟩⟩, ⟨.polynomial 66, [92, 89, 26], ⟨259, true, (57047/125000)⟩⟩, ⟨.polynomial 68, [91, 90, 37], ⟨279, true, (363401/1000000)⟩⟩, ⟨.polynomial 99, [49, 46, 27], ⟨349, true, (229031/500000)⟩⟩]
def state89 : List Endpoint := [⟨349, true, (229031/500000)⟩, ⟨279, true, (363401/1000000)⟩, ⟨259, true, (57047/125000)⟩, ⟨245, true, (169873/500000)⟩, ⟨235, true, (189213/500000)⟩, ⟨58, true, (483459/1000000)⟩, ⟨14, true, (412597/1000000)⟩, ⟨38, true, (349091/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 69, [89, 15, 81], ⟨356, true, (176951/500000)⟩⟩, ⟨.polynomial 70, [84, 20, 50], ⟨148, true, (16577/50000)⟩⟩, ⟨.polynomial 71, [21, 30, 81], ⟨489, true, (154969/500000)⟩⟩, ⟨.polynomial 72, [84, 83, 34], ⟨568, true, (6649/20000)⟩⟩, ⟨.polynomial 2, [18, 101, 104, 9, 79], ⟨56, true, (28083/125000)⟩⟩, ⟨.polynomial 3, [8, 97, 17, 100, 72], ⟨246, true, (137487/1000000)⟩⟩, ⟨.polynomial 87, [19, 98, 0, 64, 75], ⟨126, true, (94161/1000000)⟩⟩, ⟨.polynomial 4, [21, 98, 14, 60, 84], ⟨358, true, (159661/1000000)⟩⟩]
def state90 : List Endpoint := [⟨358, true, (159661/1000000)⟩, ⟨126, true, (94161/1000000)⟩, ⟨246, true, (137487/1000000)⟩, ⟨56, true, (28083/125000)⟩, ⟨568, true, (6649/20000)⟩, ⟨489, true, (154969/500000)⟩, ⟨148, true, (16577/50000)⟩, ⟨356, true, (176951/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 5, [16, 0, 15, 98, 84], ⟨138, true, (149599/500000)⟩⟩, ⟨.polynomial 95, [109, 1, 16, 8, 85], ⟨368, true, (163523/1000000)⟩⟩, ⟨.polynomial 9, [51, 7, 22, 101, 75], ⟨248, true, (1387/10000)⟩⟩, ⟨.polynomial 88, [24, 43, 5, 94, 34], ⟨247, true, (76879/500000)⟩⟩, ⟨.polynomial 89, [0, 68, 24, 95, 82], ⟨479, true, (47809/500000)⟩⟩, ⟨.polynomial 74, [27, 94, 8, 102, 46], ⟨57, true, (8779/50000)⟩⟩, ⟨.polynomial 11, [116, 70, 112, 27, 88], ⟨129, true, (55349/500000)⟩⟩, ⟨.polynomial 13, [23, 97, 113, 105, 88], ⟨139, true, (71371/500000)⟩⟩]
def state91 : List Endpoint := [⟨139, true, (71371/500000)⟩, ⟨129, true, (55349/500000)⟩, ⟨57, true, (8779/50000)⟩, ⟨479, true, (47809/500000)⟩, ⟨247, true, (76879/500000)⟩, ⟨248, true, (1387/10000)⟩, ⟨368, true, (163523/1000000)⟩, ⟨138, true, (149599/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨139, true, (71371/500000)⟩, ⟨129, true, (55349/500000)⟩, ⟨57, true, (8779/50000)⟩, ⟨479, true, (47809/500000)⟩, ⟨247, true, (76879/500000)⟩, ⟨248, true, (1387/10000)⟩, ⟨368, true, (163523/1000000)⟩, ⟨138, true, (149599/500000)⟩, ⟨358, true, (159661/1000000)⟩, ⟨126, true, (94161/1000000)⟩, ⟨246, true, (137487/1000000)⟩, ⟨56, true, (28083/125000)⟩, ⟨568, true, (6649/20000)⟩, ⟨489, true, (154969/500000)⟩, ⟨148, true, (16577/50000)⟩, ⟨356, true, (176951/500000)⟩, ⟨349, true, (229031/500000)⟩, ⟨279, true, (363401/1000000)⟩, ⟨259, true, (57047/125000)⟩, ⟨235, true, (189213/500000)⟩, ⟨14, true, (412597/1000000)⟩, ⟨38, true, (349091/1000000)⟩, ⟨57, false, (21563/62500)⟩, ⟨27, true, (38399/125000)⟩, ⟨24, true, (185153/500000)⟩, ⟨249, true, (712869/1000000)⟩, ⟨124, true, (712869/1000000)⟩, ⟨35, true, (360521/500000)⟩, ⟨37, true, (204153/500000)⟩, ⟨478, true, (60667/500000)⟩, ⟨179, true, (52339/500000)⟩, ⟨78, false, (410163/1000000)⟩, ⟨17, true, (226597/1000000)⟩, ⟨16, true, (63617/500000)⟩, ⟨579, true, (131891/1000000)⟩, ⟨378, true, (6209/40000)⟩, ⟨169, true, (53093/500000)⟩, ⟨46, false, (166323/500000)⟩, ⟨167, true, (194033/1000000)⟩, ⟨234, true, (141651/1000000)⟩, ⟨258, true, (388147/1000000)⟩, ⟨239, true, (61141/200000)⟩, ⟨79, true, (4549/20000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨245, false, (39996162547/62500000000)⟩, ⟨58, false, (48931137913/62500000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨28, false, (484401076477/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 33, 35, 36, 37, 41, 42, 43, 46, 52, 54, 56, 57, 59, 60, 64, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 90, [23, 69, 28, 74, 22], ⟨237, true, (48217/250000)⟩⟩, ⟨.polynomial 15, [26, 63, 2, 65, 48], ⟨149, true, (10757/100000)⟩⟩, ⟨.polynomial 75, [77, 23, 14, 85, 42, 82, 58], ⟨268, true, (58773/500000)⟩⟩, ⟨.polynomial 20, [29, 80, 17, 84, 8, 36, 49], ⟨46, true, (139899/1000000)⟩⟩, ⟨.polynomial 21, [2, 85, 5, 0, 29, 37, 54], ⟨69, true, (67061/500000)⟩⟩, ⟨.polynomial 100, [76, 0, 18, 85, 21, 82, 42], ⟨389, true, (63053/250000)⟩⟩, ⟨.polynomial 91, [71, 34, 14, 85, 77, 8, 37], ⟨345, true, (168591/1000000)⟩⟩, ⟨.polynomial 101, [78, 49, 20, 35, 1, 86, 52], ⟨78, true, (215423/1000000)⟩⟩]
def state92 : List Endpoint := [⟨78, true, (215423/1000000)⟩, ⟨345, true, (168591/1000000)⟩, ⟨389, true, (63053/250000)⟩, ⟨69, true, (67061/500000)⟩, ⟨46, true, (139899/1000000)⟩, ⟨268, true, (58773/500000)⟩, ⟨149, true, (10757/100000)⟩, ⟨237, true, (48217/250000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 97, [76, 26, 44, 27, 8, 83, 56], ⟨369, true, (11997/100000)⟩⟩, ⟨.polynomial 31, [36, 38, 17, 88, 30, 75, 61], ⟨347, true, (172181/1000000)⟩⟩, ⟨.polynomial 77, [49, 69, 35, 45, 51, 39, 55], ⟨278, true, (101269/500000)⟩⟩, ⟨.polynomial 92, [37, 70, 9, 0, 12, 40, 60], ⟨178, true, (117263/1000000)⟩⟩, ⟨.polynomial 78, [36, 42, 32, 29, 94, 15, 62], ⟨79, true, (114043/500000)⟩⟩, ⟨.polynomial 35, [40, 72, 21, 0, 34, 47, 65], ⟨379, true, (2984/15625)⟩⟩, ⟨.polynomial 39, [94, 91, 20], ⟨38, true, (349523/1000000)⟩⟩, ⟨.polynomial 40, [95, 10, 6], ⟨39, true, (86773/250000)⟩⟩]
def state93 : List Endpoint := [⟨39, true, (86773/250000)⟩, ⟨38, true, (349523/1000000)⟩, ⟨379, true, (2984/15625)⟩, ⟨79, true, (114043/500000)⟩, ⟨178, true, (117263/1000000)⟩, ⟨278, true, (101269/500000)⟩, ⟨347, true, (172181/1000000)⟩, ⟨369, true, (11997/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 42, [95, 3, 19], ⟨49, true, (6511/15625)⟩⟩, ⟨.polynomial 81, [19, 9, 77], ⟨58, true, (484003/1000000)⟩⟩, ⟨.polynomial 43, [17, 92, 87], ⟨235, true, (94717/250000)⟩⟩, ⟨.polynomial 44, [95, 91, 10], ⟨239, true, (30597/100000)⟩⟩, ⟨.polynomial 45, [24, 94, 86], ⟨245, true, (169879/500000)⟩⟩, ⟨.polynomial 47, [30, 94, 59], ⟨127, true, (190597/500000)⟩⟩, ⟨.polynomial 51, [85, 51, 10], ⟨148, true, (331597/1000000)⟩⟩, ⟨.polynomial 93, [52, 26, 82], ⟨489, true, (4843/15625)⟩⟩]
def state94 : List Endpoint := [⟨489, true, (4843/15625)⟩, ⟨148, true, (331597/1000000)⟩, ⟨127, true, (190597/500000)⟩, ⟨245, true, (169879/500000)⟩, ⟨239, true, (30597/100000)⟩, ⟨235, true, (94717/250000)⟩, ⟨58, true, (484003/1000000)⟩, ⟨49, true, (6511/15625)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 55, [5, 75], ⟨234, true, (70933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 22, 102, 106, 45, 51, 2], ⟨146, true, (106113/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 23, 103, 107, 9, 51, 2], ⟨469, true, (103303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 24, 104, 108, 59, 5, 15], ⟨167, true, (97233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [86, 25, 105, 109, 15, 45, 87], ⟨679, true, (88847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [85, 44, 40, 109, 14, 37], ⟨368, true, (20463/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 45, 41, 110, 108, 30, 92], ⟨169, true, (26551/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [87, 100, 33, 59, 114, 12], ⟨237, true, (38601/200000)⟩⟩]
def state95 : List Endpoint := [⟨237, true, (38601/200000)⟩, ⟨169, true, (26551/250000)⟩, ⟨368, true, (20463/125000)⟩, ⟨679, true, (88847/500000)⟩, ⟨167, true, (97233/500000)⟩, ⟨469, true, (103303/250000)⟩, ⟨146, true, (106113/250000)⟩, ⟨234, true, (70933/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨237, true, (38601/200000)⟩, ⟨169, true, (26551/250000)⟩, ⟨368, true, (20463/125000)⟩, ⟨679, true, (88847/500000)⟩, ⟨167, true, (97233/500000)⟩, ⟨469, true, (103303/250000)⟩, ⟨146, true, (106113/250000)⟩, ⟨234, true, (70933/500000)⟩, ⟨489, true, (4843/15625)⟩, ⟨127, true, (190597/500000)⟩, ⟨245, true, (169879/500000)⟩, ⟨239, true, (30597/100000)⟩, ⟨58, true, (484003/1000000)⟩, ⟨39, true, (86773/250000)⟩, ⟨38, true, (349523/1000000)⟩, ⟨379, true, (2984/15625)⟩, ⟨178, true, (117263/1000000)⟩, ⟨347, true, (172181/1000000)⟩, ⟨369, true, (11997/100000)⟩, ⟨345, true, (168591/1000000)⟩, ⟨69, true, (67061/500000)⟩, ⟨149, true, (10757/100000)⟩, ⟨129, true, (55349/500000)⟩, ⟨247, true, (76879/500000)⟩, ⟨138, true, (149599/500000)⟩, ⟨126, true, (94161/1000000)⟩, ⟨246, true, (137487/1000000)⟩, ⟨356, true, (176951/500000)⟩, ⟨279, true, (363401/1000000)⟩, ⟨259, true, (57047/125000)⟩, ⟨14, true, (412597/1000000)⟩, ⟨249, true, (712869/1000000)⟩, ⟨124, true, (712869/1000000)⟩, ⟨35, true, (360521/500000)⟩, ⟨478, true, (60667/500000)⟩, ⟨17, true, (226597/1000000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨359, false, (712013/1000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨38, false, (249302395169/500000000000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (143980386533/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23, 25, 27, 30, 33, 36, 39, 41, 42, 47, 49, 50, 52, 57, 58, 59, 61, 64, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [46, 2, 66, 69, 33, 12], ⟨56, true, (44953/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [47, 3, 67, 70, 69, 18, 35], ⟨467, true, (113053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [47, 55, 37, 70, 16, 63, 26], ⟨378, true, (155433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 9, 28, 29, 32, 57, 55], ⟨569, true, (271037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [47, 57, 13, 27, 35, 25], ⟨479, true, (4781/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 58, 14, 28, 34, 59, 57], ⟨579, true, (132009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 11, 68, 32, 77, 36, 73], ⟨16, true, (127333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 2, 35, 30, 78, 37, 74], ⟨17, true, (227159/1000000)⟩⟩]
def state96 : List Endpoint := [⟨17, true, (227159/1000000)⟩, ⟨16, true, (127333/1000000)⟩, ⟨579, true, (132009/1000000)⟩, ⟨479, true, (4781/50000)⟩, ⟨569, true, (271037/1000000)⟩, ⟨378, true, (155433/1000000)⟩, ⟨467, true, (113053/1000000)⟩, ⟨56, true, (44953/200000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [48, 4, 70, 73, 18, 39], ⟨246, true, (137489/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [49, 5, 71, 74, 52, 66, 30], ⟨146, false, (303573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [47, 4, 25, 69, 71, 65, 18], ⟨478, true, (121337/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 15, 9, 64, 43, 2], ⟨247, true, (153799/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 61, 6, 62, 45, 26, 25], ⟨37, true, (81747/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [49, 62, 7, 63, 12, 79, 33], ⟨67, true, (60619/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 63, 8, 64, 41, 16, 32], ⟨367, true, (168319/1000000)⟩⟩, ⟨.polynomial 57, [1, 66], ⟨35, true, (11267/15625)⟩⟩]
def state97 : List Endpoint := [⟨35, true, (11267/15625)⟩, ⟨367, true, (168319/1000000)⟩, ⟨67, true, (60619/500000)⟩, ⟨37, true, (81747/200000)⟩, ⟨247, true, (153799/1000000)⟩, ⟨478, true, (121337/1000000)⟩, ⟨146, false, (303573/500000)⟩, ⟨246, true, (137489/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨35, true, (11267/15625)⟩, ⟨367, true, (168319/1000000)⟩, ⟨37, true, (81747/200000)⟩, ⟨247, true, (153799/1000000)⟩, ⟨478, true, (121337/1000000)⟩, ⟨146, false, (303573/500000)⟩, ⟨17, true, (227159/1000000)⟩, ⟨16, true, (127333/1000000)⟩, ⟨479, true, (4781/50000)⟩, ⟨569, true, (271037/1000000)⟩, ⟨378, true, (155433/1000000)⟩, ⟨467, true, (113053/1000000)⟩, ⟨237, true, (38601/200000)⟩, ⟨169, true, (26551/250000)⟩, ⟨368, true, (20463/125000)⟩, ⟨679, true, (88847/500000)⟩, ⟨167, true, (97233/500000)⟩, ⟨234, true, (70933/500000)⟩, ⟨239, true, (30597/100000)⟩, ⟨178, true, (117263/1000000)⟩, ⟨345, true, (168591/1000000)⟩, ⟨149, true, (10757/100000)⟩, ⟨129, true, (55349/500000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨128, false, (820426993367/1000000000000)⟩, ⟨259, false, (712013/1000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨15, false, (145832173753/250000000000)⟩, ⟨14, false, (344629/500000)⟩, ⟨35, false, (423157/500000)⟩, ⟨34, false, (393868060021/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (116419170937/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 27, 32, 35, 37, 38, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 58, [46, 11], ⟨124, true, (712903/1000000)⟩⟩, ⟨.polynomial 59, [47, 12], ⟨249, true, (712903/1000000)⟩⟩, ⟨.polynomial 62, [54, 9, 43], ⟨13, true, (313333/1000000)⟩⟩, ⟨.polynomial 0, [55, 52, 17], ⟨38, true, (43713/125000)⟩⟩, ⟨.polynomial 63, [55, 10, 42], ⟨14, true, (413159/1000000)⟩⟩, ⟨.polynomial 64, [17, 52, 47], ⟨235, true, (75801/200000)⟩⟩, ⟨.polynomial 1, [9, 53, 46], ⟨245, true, (339799/1000000)⟩⟩, ⟨.polynomial 66, [55, 52, 16], ⟨259, true, (457037/1000000)⟩⟩]
def state98 : List Endpoint := [⟨259, true, (457037/1000000)⟩, ⟨245, true, (339799/1000000)⟩, ⟨235, true, (75801/200000)⟩, ⟨14, true, (413159/1000000)⟩, ⟨38, true, (43713/125000)⟩, ⟨13, true, (313333/1000000)⟩, ⟨249, true, (712903/1000000)⟩, ⟨124, true, (712903/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 68, [54, 53, 23], ⟨279, true, (181847/500000)⟩⟩, ⟨.polynomial 69, [51, 10, 45], ⟨356, true, (354319/1000000)⟩⟩, ⟨.polynomial 70, [48, 14, 29], ⟨148, true, (829/2500)⟩⟩, ⟨.polynomial 71, [15, 19, 45], ⟨489, true, (309957/1000000)⟩⟩, ⟨.polynomial 3, [5, 57, 10, 60, 38], ⟨246, true, (137499/1000000)⟩⟩, ⟨.polynomial 87, [12, 58, 0, 35, 41], ⟨126, true, (94167/1000000)⟩⟩, ⟨.polynomial 102, [69, 56, 16, 8, 46], ⟨237, true, (193263/1000000)⟩⟩, ⟨.polynomial 4, [15, 59, 11, 35, 48], ⟨358, true, (6399/40000)⟩⟩]
def state99 : List Endpoint := [⟨358, true, (6399/40000)⟩, ⟨237, true, (193263/1000000)⟩, ⟨126, true, (94167/1000000)⟩, ⟨246, true, (137499/1000000)⟩, ⟨489, true, (309957/1000000)⟩, ⟨148, true, (829/2500)⟩, ⟨356, true, (354319/1000000)⟩, ⟨279, true, (181847/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 95, [68, 0, 12, 6, 48], ⟨368, true, (81993/500000)⟩⟩, ⟨.polynomial 9, [34, 5, 15, 61, 41], ⟨248, true, (138791/1000000)⟩⟩, ⟨.polynomial 88, [17, 29, 5, 56, 23], ⟨247, true, (76903/500000)⟩⟩, ⟨.polynomial 89, [0, 40, 17, 57, 48], ⟨479, true, (95629/1000000)⟩⟩, ⟨.polynomial 11, [74, 41, 70, 19, 51], ⟨129, true, (6919/62500)⟩⟩, ⟨.polynomial 13, [18, 58, 71, 64, 51], ⟨139, true, (71379/500000)⟩⟩, ⟨.polynomial 15, [20, 59, 1, 61, 48], ⟨149, true, (4303/40000)⟩⟩, ⟨.polynomial 20, [22, 72, 12, 76, 5, 30, 48], ⟨46, true, (139941/1000000)⟩⟩]
def state100 : List Endpoint := [⟨46, true, (139941/1000000)⟩, ⟨149, true, (4303/40000)⟩, ⟨139, true, (71379/500000)⟩, ⟨129, true, (6919/62500)⟩, ⟨479, true, (95629/1000000)⟩, ⟨247, true, (76903/500000)⟩, ⟨248, true, (138791/1000000)⟩, ⟨368, true, (81993/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨46, true, (139941/1000000)⟩, ⟨149, true, (4303/40000)⟩, ⟨139, true, (71379/500000)⟩, ⟨129, true, (6919/62500)⟩, ⟨479, true, (95629/1000000)⟩, ⟨247, true, (76903/500000)⟩, ⟨368, true, (81993/500000)⟩, ⟨237, true, (193263/1000000)⟩, ⟨126, true, (94167/1000000)⟩, ⟨356, true, (354319/1000000)⟩, ⟨279, true, (181847/500000)⟩, ⟨259, true, (457037/1000000)⟩, ⟨235, true, (75801/200000)⟩, ⟨14, true, (413159/1000000)⟩, ⟨249, true, (712903/1000000)⟩, ⟨124, true, (712903/1000000)⟩, ⟨35, true, (11267/15625)⟩, ⟨478, true, (121337/1000000)⟩, ⟨16, true, (127333/1000000)⟩, ⟨378, true, (155433/1000000)⟩, ⟨169, true, (26551/250000)⟩, ⟨167, true, (97233/500000)⟩, ⟨234, true, (70933/500000)⟩, ⟨239, true, (30597/100000)⟩, ⟨589, false, (569373630163/1000000000000)⟩, ⟨349, false, (397259434021/500000000000)⟩, ⟨125, false, (799376003963/1000000000000)⟩, ⟨249, false, (865699/1000000)⟩, ⟨124, false, (866309049803/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 7, 9, 10, 14, 15, 16, 18, 19, 22, 23, 24, 28, 31, 34, 37, 40, 41, 42, 47, 48, 51, 52, 53, 58, 59, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 21, [1, 44, 3, 0, 14, 18, 28], ⟨69, true, (16777/125000)⟩⟩, ⟨.polynomial 97, [35, 12, 21, 13, 3, 41, 27], ⟨369, true, (60067/500000)⟩⟩, ⟨.polynomial 77, [24, 31, 16, 21, 25, 19, 27], ⟨278, true, (202799/1000000)⟩⟩, ⟨.polynomial 92, [18, 32, 4, 0, 6, 20, 30], ⟨178, true, (58651/500000)⟩⟩, ⟨.polynomial 39, [47, 45, 10], ⟨38, true, (174993/500000)⟩⟩, ⟨.polynomial 40, [48, 4, 3], ⟨39, true, (6947/20000)⟩⟩, ⟨.polynomial 43, [13, 45, 41], ⟨235, true, (379263/1000000)⟩⟩, ⟨.polynomial 47, [15, 45, 28], ⟨127, true, (381633/1000000)⟩⟩]
def state101 : List Endpoint := [⟨127, true, (381633/1000000)⟩, ⟨235, true, (379263/1000000)⟩, ⟨39, true, (6947/20000)⟩, ⟨38, true, (174993/500000)⟩, ⟨178, true, (58651/500000)⟩, ⟨278, true, (202799/1000000)⟩, ⟨369, true, (60067/500000)⟩, ⟨69, true, (16777/125000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 51, [40, 25, 4], ⟨148, true, (331639/1000000)⟩⟩, ⟨.polynomial 93, [26, 13, 38], ⟨489, true, (154983/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 42, 2, 15, 21, 43, 41], ⟨579, true, (1651/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [35, 40, 0, 41, 27, 6, 5], ⟨37, true, (204503/500000)⟩⟩]
def state102 : List Endpoint := [⟨37, true, (204503/500000)⟩, ⟨579, true, (1651/12500)⟩, ⟨489, true, (154983/500000)⟩, ⟨148, true, (331639/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-174993/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-11267/15625),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-413159/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-379263/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-712903/1000000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-712903/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-457037/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-154983/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-331639/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-204503/500000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-181847/500000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-354319/1000000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[0])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (174993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((174993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (11267/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((11267/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (413159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((413159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (379263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((379263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (712903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((712903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (712903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((712903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (457037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((457037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (154983/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((154983/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (331639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((331639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (204503/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((204503/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (181847/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((181847/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (354319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((354319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((47751/250000),(453383/1000000)), ((17137/125000),(453259/1000000)), ((628221/1000000),(207403/250000)), ((581893/1000000),(207403/250000)), ((593971/1000000),(207403/250000)), ((76717/125000),(865739/1000000)), ((114967/500000),(47639/100000)), ((47751/250000),(37687/100000)), ((125157/250000),(369407/500000)), ((513517/1000000),(756433/1000000)), ((433983/500000),1), ((286711/1000000),(483131/1000000)), ((17137/125000),(93679/250000)), ((164449/200000),1)]

def box0 : Box := [((180153/1000000),(114063/250000)), ((134927/1000000),(467051/1000000)), ((38261/62500),(423157/500000)), ((506771/1000000),(423157/500000)), ((579789/1000000),(423157/500000)), ((18541/31250),(869411/1000000)), ((227159/1000000),(101273/200000)), ((180153/1000000),(197533/500000)), ((485049/1000000),(37769/50000)), ((60447/125000),(191699/250000)), ((411313/500000),1), ((4256/15625),(252339/500000)), ((134927/1000000),(201689/500000)), ((810249/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(134927/1000000)⟩, ⟨1,11,true,(4256/15625)⟩, ⟨2,2,true,(38261/62500)⟩, ⟨3,0,false,(114063/250000)⟩, ⟨3,5,true,(18541/31250)⟩, ⟨4,12,true,(134927/1000000)⟩, ⟨5,1,false,(467051/1000000)⟩, ⟨6,13,true,(810249/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((180153/1000000),(114063/250000)), ((134927/1000000),(467051/1000000)), ((38261/62500),(20949/25000)), ((556041/1000000),(423157/500000)), ((147991/250000),(423157/500000)), ((595987/1000000),(869411/1000000)), ((227159/1000000),(101273/200000)), ((180153/1000000),(197533/500000)), ((485049/1000000),(37769/50000)), ((60447/125000),(191699/250000)), ((211721/250000),1), ((4256/15625),(252339/500000)), ((134927/1000000),(389277/1000000)), ((810249/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,true,(595987/1000000)⟩, ⟨8,4,true,(147991/250000)⟩, ⟨8,12,false,(389277/1000000)⟩, ⟨9,2,false,(20949/25000)⟩, ⟨9,3,true,(512183/1000000)⟩, ⟨9,10,true,(211721/250000)⟩, ⟨10,3,true,(68909/125000)⟩, ⟨11,3,true,(556041/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((180153/1000000),(114063/250000)), ((134927/1000000),(467051/1000000)), ((38261/62500),(20949/25000)), ((556041/1000000),(423157/500000)), ((147991/250000),(423157/500000)), ((595987/1000000),(86927/100000)), ((227927/1000000),(101273/200000)), ((182273/1000000),(193887/500000)), ((498621/1000000),(93919/125000)), ((506717/1000000),(47821/62500)), ((211721/250000),1), ((4256/15625),(252339/500000)), ((134927/1000000),(389277/1000000)), ((810249/1000000),1)]
def cutGroup2 : List Cut := [⟨12,5,false,(86927/100000)⟩, ⟨13,9,false,(47821/62500)⟩, ⟨14,7,true,(182273/1000000)⟩, ⟨15,7,false,(193887/500000)⟩, ⟨16,6,true,(227927/1000000)⟩, ⟨17,8,false,(93919/125000)⟩, ⟨18,9,true,(506717/1000000)⟩, ⟨19,8,true,(498621/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((182273/1000000),(114063/250000)), ((6763/50000),(467051/1000000)), ((38261/62500),(20949/25000)), ((556041/1000000),(20949/25000)), ((147991/250000),(20949/25000)), ((595987/1000000),(867717/1000000)), ((227927/1000000),(486881/1000000)), ((182273/1000000),(193887/500000)), ((498621/1000000),(93919/125000)), ((506717/1000000),(47821/62500)), ((211721/250000),1), ((4256/15625),(98769/200000)), ((6763/50000),(389277/1000000)), ((810249/1000000),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(486881/1000000)⟩, ⟨21,4,false,(20949/25000)⟩, ⟨22,5,false,(867717/1000000)⟩, ⟨23,12,true,(6763/50000)⟩, ⟨24,1,true,(6763/50000)⟩, ⟨25,0,true,(182273/1000000)⟩, ⟨26,3,false,(20949/25000)⟩, ⟨27,11,false,(98769/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((182273/1000000),(227279/500000)), ((67839/500000),(458697/1000000)), ((311511/500000),(20949/25000)), ((556041/1000000),(20949/25000)), ((147991/250000),(20949/25000)), ((60693/100000),(867717/1000000)), ((227927/1000000),(486881/1000000)), ((182273/1000000),(193887/500000)), ((498621/1000000),(93919/125000)), ((506717/1000000),(47821/62500)), ((211721/250000),1), ((35333/125000),(98769/200000)), ((67839/500000),(389277/1000000)), ((163393/200000),1)]
def cutGroup4 : List Cut := [⟨0,1,true,(67839/500000)⟩, ⟨1,11,true,(35333/125000)⟩, ⟨2,2,true,(311511/500000)⟩, ⟨3,0,false,(227279/500000)⟩, ⟨4,12,true,(67839/500000)⟩, ⟨5,1,false,(458697/1000000)⟩, ⟨6,13,true,(163393/200000)⟩, ⟨7,5,true,(60693/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((182273/1000000),(227279/500000)), ((67839/500000),(458697/1000000)), ((311511/500000),(416261/500000)), ((573449/1000000),(20949/25000)), ((118543/200000),(20949/25000)), ((60693/100000),(34703/40000)), ((227927/1000000),(486881/1000000)), ((182273/1000000),(193887/500000)), ((498621/1000000),(93919/125000)), ((506717/1000000),(759809/1000000)), ((861169/1000000),1), ((35333/125000),(98769/200000)), ((67839/500000),(380923/1000000)), ((163393/200000),1)]
def cutGroup5 : List Cut := [⟨8,4,true,(118543/200000)⟩, ⟨8,12,false,(380923/1000000)⟩, ⟨9,2,false,(416261/500000)⟩, ⟨9,10,true,(861169/1000000)⟩, ⟨10,3,true,(572643/1000000)⟩, ⟨11,3,true,(573449/1000000)⟩, ⟨12,5,false,(34703/40000)⟩, ⟨13,9,false,(759809/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((182273/1000000),(227279/500000)), ((67839/500000),(458697/1000000)), ((311511/500000),(416261/500000)), ((573449/1000000),(20949/25000)), ((118543/200000),(416261/500000)), ((60693/100000),(34703/40000)), ((114339/500000),(240137/500000)), ((187383/1000000),(380687/1000000)), ((124843/250000),(371827/500000)), ((255371/500000),(759809/1000000)), ((861169/1000000),1), ((35333/125000),(98769/200000)), ((67839/500000),(380923/1000000)), ((163393/200000),1)]
def cutGroup6 : List Cut := [⟨14,7,true,(187383/1000000)⟩, ⟨15,7,false,(380687/1000000)⟩, ⟨16,6,true,(114339/500000)⟩, ⟨17,8,false,(371827/500000)⟩, ⟨18,9,true,(255371/500000)⟩, ⟨19,8,true,(124843/250000)⟩, ⟨20,6,false,(240137/500000)⟩, ⟨21,4,false,(416261/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((187383/1000000),(227279/500000)), ((68467/500000),(458697/1000000)), ((311511/500000),(416261/500000)), ((573449/1000000),(416261/500000)), ((118543/200000),(416261/500000)), ((60693/100000),(433271/500000)), ((114339/500000),(240137/500000)), ((187383/1000000),(380687/1000000)), ((124843/250000),(371827/500000)), ((255371/500000),(759809/1000000)), ((861169/1000000),1), ((286711/1000000),(487711/1000000)), ((135911/1000000),(380923/1000000)), ((163393/200000),1)]
def cutGroup7 : List Cut := [⟨22,5,false,(433271/500000)⟩, ⟨23,12,true,(135911/1000000)⟩, ⟨24,1,true,(135911/1000000)⟩, ⟨25,0,true,(187383/1000000)⟩, ⟨26,3,false,(416261/500000)⟩, ⟨27,11,false,(487711/1000000)⟩, ⟨0,1,true,(68467/500000)⟩, ⟨1,11,true,(286711/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((187383/1000000),(453383/1000000)), ((68467/500000),(453259/1000000)), ((628221/1000000),(416261/500000)), ((573449/1000000),(416261/500000)), ((593971/1000000),(416261/500000)), ((76717/125000),(433271/500000)), ((114339/500000),(240137/500000)), ((187383/1000000),(380687/1000000)), ((124843/250000),(371827/500000)), ((255371/500000),(759809/1000000)), ((861169/1000000),1), ((286711/1000000),(487711/1000000)), ((68467/500000),(75097/200000)), ((164449/200000),1)]
def cutGroup8 : List Cut := [⟨2,2,true,(628221/1000000)⟩, ⟨3,0,false,(453383/1000000)⟩, ⟨4,12,true,(68467/500000)⟩, ⟨5,1,false,(453259/1000000)⟩, ⟨6,13,true,(164449/200000)⟩, ⟨7,5,true,(76717/125000)⟩, ⟨8,4,true,(593971/1000000)⟩, ⟨8,12,false,(75097/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((187383/1000000),(453383/1000000)), ((68467/500000),(453259/1000000)), ((628221/1000000),(207403/250000)), ((581893/1000000),(416261/500000)), ((593971/1000000),(416261/500000)), ((76717/125000),(866301/1000000)), ((114967/500000),(240137/500000)), ((47751/250000),(37687/100000)), ((124843/250000),(371827/500000)), ((255371/500000),(756433/1000000)), ((433983/500000),1), ((286711/1000000),(487711/1000000)), ((68467/500000),(75097/200000)), ((164449/200000),1)]
def cutGroup9 : List Cut := [⟨9,2,false,(207403/250000)⟩, ⟨9,10,true,(433983/500000)⟩, ⟨10,3,true,(581893/1000000)⟩, ⟨12,5,false,(866301/1000000)⟩, ⟨13,9,false,(756433/1000000)⟩, ⟨14,7,true,(47751/250000)⟩, ⟨15,7,false,(37687/100000)⟩, ⟨16,6,true,(114967/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((187383/1000000),(453383/1000000)), ((17137/125000),(453259/1000000)), ((628221/1000000),(207403/250000)), ((581893/1000000),(416261/500000)), ((593971/1000000),(207403/250000)), ((76717/125000),(865739/1000000)), ((114967/500000),(47639/100000)), ((47751/250000),(37687/100000)), ((125157/250000),(369407/500000)), ((513517/1000000),(756433/1000000)), ((433983/500000),1), ((286711/1000000),(487711/1000000)), ((17137/125000),(75097/200000)), ((164449/200000),1)]
def cutGroup10 : List Cut := [⟨17,8,false,(369407/500000)⟩, ⟨18,9,true,(513517/1000000)⟩, ⟨19,8,true,(125157/250000)⟩, ⟨20,6,false,(47639/100000)⟩, ⟨21,4,false,(207403/250000)⟩, ⟨22,5,false,(865739/1000000)⟩, ⟨23,12,true,(17137/125000)⟩, ⟨24,1,true,(17137/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,0,true,(47751/250000)⟩, ⟨26,3,false,(207403/250000)⟩, ⟨27,11,false,(483131/1000000)⟩, ⟨27,12,false,(93679/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  exact coordinate_bounds p hbox hs hstate102


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-132376833069/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-37748402019/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-7554007143/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-69438439/976562500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-261828262487/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12162178017/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-37499310907/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4955130571/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-55569281/400000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((12049599631/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-22169631323/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-63512078063/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2744833959/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-103234514969/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((18289389231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-24900097403/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-71903876627/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (4,6,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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

def seeds : List Endpoint := [⟨589, false, (16382855127/31250000000)⟩, ⟨489, false, (7671382089/15625000000)⟩, ⟨148, false, (273835496159/500000000000)⟩, ⟨139, false, (4300202723/7812500000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨59, false, (35015167121/62500000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨39, false, (11605078819/15625000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨27, false, (14760182741/31250000000)⟩, ⟨25, false, (623891052199/1000000000000)⟩, ⟨24, false, (623912180311/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (171896019747/500000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨138, true, (65349529169/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨345, true, (42597/250000)⟩, ⟨289, true, (45438737411/125000000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (384474956501/1000000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (83499327/200000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (224882836623/500000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (29388385027/100000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (436568678469/1000000000000)⟩, ⟨29, true, (2818162513/25000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (16382855127/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((16382855127/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (7671382089/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((7671382089/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (273835496159/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((273835496159/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4300202723/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4300202723/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (39086038727/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((39086038727/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (173129/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((173129/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (1558444387/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((1558444387/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (843043259933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((843043259933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (173129/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((173129/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (779082469867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((779082469867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (107863/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((107863/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (107598266601/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((107598266601/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (955282617/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((955282617/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (35015167121/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((35015167121/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (752148817503/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((752148817503/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (27988412641/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((27988412641/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (134947/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((134947/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (576819269781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((576819269781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (11605078819/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((11605078819/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (29878893611/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((29878893611/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (27988412641/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((27988412641/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (207403/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((207403/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (191376773287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((191376773287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (116716637183/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((116716637183/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (14760182741/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((14760182741/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (623891052199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((623891052199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (623912180311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((623912180311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (171896019747/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-171896019747/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (155719390317/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-155719390317/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (65349529169/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-65349529169/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (2394277757/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-2394277757/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (146829666271/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-146829666271/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (42597/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-42597/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (45438737411/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-45438737411/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (384474956501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-384474956501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (83499327/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-83499327/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (77253155781/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-77253155781/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (224882836623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-224882836623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (29388385027/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-29388385027/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (436568678469/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-436568678469/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (2818162513/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-2818162513/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (-1,[36, 48]), (1,[38, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 2 7 8 9
def clause : Clause := [[(1,[278, 359]), (-1,[789, 235]), (-1,[289, 357]), (-1,[279, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(1,[678, 359]), (-1,[789, 356]), (-1,[689, 357]), (-1,[679, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 0 3 6 8
def clause : Clause := [[(-1,[36, 578]), (1,[368, 57]), (-1,[68, 357]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [[(-1,[235, 269]), (1,[236, 259]), (-1,[239, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(1,[356, 579]), (-1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (1,[35, 346]), (-1,[36, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 7 3 4 8 9
def clause : Clause := [[(-1,[348, 79]), (-1,[489, 37]), (-1,[389, 47]), (1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (-1,[267, 345]), (1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨9,5,1,6,8⟩
def clause : Clause := [[(-1,[159, 689]), (1,[569, 189]), (-1,[589, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 6 3 7 8 9
def clause : Clause := [[(-1,[378, 269]), (-1,[789, 236]), (-1,[389, 267]), (1,[379, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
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
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 87, 76], ⟨368, false, (292063/1000000)⟩⟩, ⟨.polynomial 1, [13, 66, 47], ⟨247, false, (102763/250000)⟩⟩, ⟨.polynomial 2, [10, 68, 60], ⟨569, false, (126629/250000)⟩⟩, ⟨.polynomial 3, [93, 79, 90, 85, 22], ⟨46, true, (103019/1000000)⟩⟩, ⟨.polynomial 4, [93, 80, 91, 84, 23], ⟨56, true, (111251/500000)⟩⟩, ⟨.polynomial 5, [92, 80, 90, 81, 24], ⟨69, true, (29321/250000)⟩⟩, ⟨.polynomial 6, [76, 64, 74, 72, 14], ⟨246, true, (130667/1000000)⟩⟩, ⟨.polynomial 7, [96, 60, 93, 62, 29], ⟨358, true, (146413/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (146413/1000000)⟩, ⟨246, true, (130667/1000000)⟩, ⟨69, true, (29321/250000)⟩, ⟨56, true, (111251/500000)⟩, ⟨46, true, (103019/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨247, false, (102763/250000)⟩, ⟨368, false, (292063/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 61, 79, 62, 12], ⟨234, true, (12883/100000)⟩⟩, ⟨.polynomial 9, [105, 51, 92, 78, 25], ⟨247, true, (13411/100000)⟩⟩, ⟨.polynomial 10, [100, 52, 93, 64, 26], ⟨347, true, (35281/250000)⟩⟩, ⟨.polynomial 11, [101, 47, 92, 64, 17], ⟨48, true, (189611/1000000)⟩⟩, ⟨.polynomial 12, [3, 48, 80, 65, 18], ⟨248, true, (32239/250000)⟩⟩, ⟨.polynomial 13, [107, 53, 91, 82, 29], ⟨129, true, (108473/1000000)⟩⟩, ⟨.polynomial 14, [102, 48, 92, 66, 17], ⟨15, true, (74137/500000)⟩⟩, ⟨.polynomial 14, [103, 49, 93, 67, 30], ⟨139, true, (145799/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (145799/1000000)⟩, ⟨15, true, (74137/500000)⟩, ⟨129, true, (108473/1000000)⟩, ⟨248, true, (32239/250000)⟩, ⟨48, true, (189611/1000000)⟩, ⟨347, true, (35281/250000)⟩, ⟨247, true, (13411/100000)⟩, ⟨234, true, (12883/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [108, 58, 99, 77, 14], ⟨17, true, (63123/500000)⟩⟩, ⟨.polynomial 16, [95, 47, 92, 51, 30], ⟨189, true, (97609/1000000)⟩⟩, ⟨.polynomial 17, [86, 52, 4, 62, 26], ⟨149, true, (53883/500000)⟩⟩, ⟨.polynomial 18, [93, 102, 69, 115, 84, 109, 36], ⟨237, true, (160353/1000000)⟩⟩, ⟨.polynomial 19, [71, 103, 53, 110, 70, 16, 37], ⟨367, true, (6599/50000)⟩⟩, ⟨.polynomial 20, [75, 97, 62, 108, 74, 100, 25], ⟨46, true, (7133/50000)⟩⟩, ⟨.polynomial 21, [63, 114, 82, 105, 9, 5, 33], ⟨78, true, (75441/500000)⟩⟩, ⟨.polynomial 22, [89, 98, 81, 103, 86, 99, 46], ⟨569, true, (8269/40000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (8269/40000)⟩, ⟨78, true, (75441/500000)⟩, ⟨46, true, (7133/50000)⟩, ⟨367, true, (6599/50000)⟩, ⟨237, true, (160353/1000000)⟩, ⟨149, true, (53883/500000)⟩, ⟨189, true, (97609/1000000)⟩, ⟨17, true, (63123/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 99, 81, 100, 82, 1, 47], ⟨679, true, (36797/250000)⟩⟩, ⟨.polynomial 24, [101, 93, 100, 18, 19, 12, 51], ⟨689, true, (38481/200000)⟩⟩, ⟨.polynomial 25, [75, 94, 55, 17, 10, 19, 37], ⟨369, true, (111031/1000000)⟩⟩, ⟨.polynomial 26, [114, 91, 103, 101, 113, 93, 52], ⟨368, true, (62383/500000)⟩⟩, ⟨.polynomial 27, [112, 93, 70, 123, 111, 95, 40], ⟨17, true, (37987/250000)⟩⟩, ⟨.polynomial 28, [72, 94, 68, 96, 71, 95, 41], ⟨167, true, (3843/31250)⟩⟩, ⟨.polynomial 29, [22, 123, 110, 102, 116, 96, 51], ⟨268, true, (24527/250000)⟩⟩, ⟨.polynomial 30, [58, 105, 87, 81, 88, 23, 36], ⟨278, true, (145271/1000000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (145271/1000000)⟩, ⟨268, true, (24527/250000)⟩, ⟨167, true, (3843/31250)⟩, ⟨17, true, (37987/250000)⟩, ⟨368, true, (62383/500000)⟩, ⟨369, true, (111031/1000000)⟩, ⟨689, true, (38481/200000)⟩, ⟨679, true, (36797/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [59, 84, 14, 82, 60, 24, 37], ⟨178, true, (56577/500000)⟩⟩, ⟨.polynomial 32, [60, 84, 7, 83, 8, 25, 38], ⟨678, true, (3777/40000)⟩⟩, ⟨.polynomial 33, [126, 15, 91, 118, 125, 76, 45], ⟨79, true, (68769/500000)⟩⟩, ⟨.polynomial 34, [122, 66, 111, 85, 121, 68, 34], ⟨57, true, (148067/1000000)⟩⟩, ⟨.polynomial 35, [88, 112, 21, 8, 124, 68, 57], ⟨168, true, (183227/1000000)⟩⟩, ⟨.polynomial 36, [91, 64, 85, 74, 90, 65, 39], ⟨379, true, (19989/125000)⟩⟩, ⟨.polynomial 37, [131, 16, 31], ⟨24, true, (366327/1000000)⟩⟩, ⟨.polynomial 38, [132, 34, 105], ⟨25, true, (204251/500000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (204251/500000)⟩, ⟨24, true, (366327/1000000)⟩, ⟨379, true, (19989/125000)⟩, ⟨168, true, (183227/1000000)⟩, ⟨57, true, (148067/1000000)⟩, ⟨79, true, (68769/500000)⟩, ⟨678, true, (3777/40000)⟩, ⟨178, true, (56577/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (204251/500000)⟩, ⟨24, true, (366327/1000000)⟩, ⟨379, true, (19989/125000)⟩, ⟨168, true, (183227/1000000)⟩, ⟨57, true, (148067/1000000)⟩, ⟨79, true, (68769/500000)⟩, ⟨678, true, (3777/40000)⟩, ⟨178, true, (56577/500000)⟩, ⟨278, true, (145271/1000000)⟩, ⟨268, true, (24527/250000)⟩, ⟨167, true, (3843/31250)⟩, ⟨17, true, (37987/250000)⟩, ⟨368, true, (62383/500000)⟩, ⟨369, true, (111031/1000000)⟩, ⟨679, true, (36797/250000)⟩, ⟨569, true, (8269/40000)⟩, ⟨46, true, (7133/50000)⟩, ⟨367, true, (6599/50000)⟩, ⟨237, true, (160353/1000000)⟩, ⟨149, true, (53883/500000)⟩, ⟨139, true, (145799/1000000)⟩, ⟨15, true, (74137/500000)⟩, ⟨129, true, (108473/1000000)⟩, ⟨248, true, (32239/250000)⟩, ⟨48, true, (189611/1000000)⟩, ⟨347, true, (35281/250000)⟩, ⟨247, true, (13411/100000)⟩, ⟨358, true, (146413/1000000)⟩, ⟨246, true, (130667/1000000)⟩, ⟨69, true, (29321/250000)⟩, ⟨56, true, (111251/500000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨489, false, (7671382089/15625000000)⟩, ⟨148, false, (273835496159/500000000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨39, false, (11605078819/15625000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨27, false, (14760182741/31250000000)⟩, ⟨25, false, (623891052199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (171896019747/500000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨138, true, (65349529169/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨345, true, (42597/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (224882836623/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (436568678469/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 71, 73, 74, 75, 76, 77, 78, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 98, 99, 102, 105, 106, 108, 109, 111, 112, 115, 116, 117, 118, 120, 123, 127, 128, 129, 130, 133, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [95, 86, 9], ⟨28, true, (71027/250000)⟩⟩, ⟨.polynomial 40, [52, 5, 72], ⟨37, false, (117709/200000)⟩⟩, ⟨.polynomial 41, [93, 89, 19], ⟨37, true, (15899/50000)⟩⟩, ⟨.polynomial 42, [94, 89, 15], ⟨38, true, (155383/500000)⟩⟩, ⟨.polynomial 43, [95, 33, 17], ⟨39, true, (64263/200000)⟩⟩, ⟨.polynomial 44, [95, 16, 69], ⟨14, true, (84487/250000)⟩⟩, ⟨.polynomial 45, [96, 11, 68], ⟨49, true, (161769/500000)⟩⟩, ⟨.polynomial 46, [25, 86, 78], ⟨235, true, (346353/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (346353/1000000)⟩, ⟨49, true, (161769/500000)⟩, ⟨14, true, (84487/250000)⟩, ⟨39, true, (64263/200000)⟩, ⟨38, true, (155383/500000)⟩, ⟨37, true, (15899/50000)⟩, ⟨37, false, (117709/200000)⟩, ⟨28, true, (71027/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [92, 84, 21], ⟨239, true, (297031/1000000)⟩⟩, ⟨.polynomial 48, [35, 88, 76], ⟨245, true, (32011/100000)⟩⟩, ⟨.polynomial 49, [90, 86, 25], ⟨259, true, (15709/40000)⟩⟩, ⟨.polynomial 50, [90, 19, 68], ⟨258, true, (331271/1000000)⟩⟩, ⟨.polynomial 51, [90, 89, 22], ⟨127, true, (19311/62500)⟩⟩, ⟨.polynomial 52, [90, 89, 27], ⟨279, true, (83297/250000)⟩⟩, ⟨.polynomial 53, [85, 31, 72], ⟨356, true, (15899/50000)⟩⟩, ⟨.polynomial 54, [79, 78, 22], ⟨148, true, (149577/500000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (149577/500000)⟩, ⟨356, true, (15899/50000)⟩, ⟨279, true, (83297/250000)⟩, ⟨127, true, (19311/62500)⟩, ⟨258, true, (331271/1000000)⟩, ⟨259, true, (15709/40000)⟩, ⟨245, true, (32011/100000)⟩, ⟨239, true, (297031/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [74, 73, 22], ⟨568, true, (11217/40000)⟩⟩, ⟨.polynomial 56, [6, 72], ⟨59, true, (2394/15625)⟩⟩, ⟨.polynomial 57, [4, 72], ⟨79, true, (22419/125000)⟩⟩, ⟨.polynomial 58, [15, 17], ⟨378, true, (65989/500000)⟩⟩, ⟨.polynomial 59, [12, 63], ⟨234, true, (144211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [75, 98, 108, 116, 115, 0, 46], ⟨346, true, (6247/31250)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [76, 99, 109, 117, 18, 105, 2], ⟨368, true, (2243/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 32, 109, 118, 17, 105, 7], ⟨146, true, (385959/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (385959/1000000)⟩, ⟨368, true, (2243/15625)⟩, ⟨346, true, (6247/31250)⟩, ⟨234, true, (144211/1000000)⟩, ⟨378, true, (65989/500000)⟩, ⟨79, true, (22419/125000)⟩, ⟨59, true, (2394/15625)⟩, ⟨568, true, (11217/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [77, 33, 110, 119, 17, 105, 85], ⟨469, true, (371027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 34, 111, 120, 36, 12, 32], ⟨167, true, (80157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [79, 35, 112, 121, 7, 12, 82], ⟨679, true, (158991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [79, 5, 43, 118, 119, 21], ⟨16, true, (93051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 13, 58, 119, 116, 48, 87], ⟨169, true, (2679/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [80, 100, 33, 26, 53, 102, 95], ⟨478, true, (10383/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 100, 2, 121, 54, 103, 14], ⟨468, true, (143301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [80, 8, 117, 122, 26, 116], ⟨69, true, (6131/50000)⟩⟩]
def state8 : List Endpoint := [⟨69, true, (6131/50000)⟩, ⟨468, true, (143301/1000000)⟩, ⟨478, true, (10383/100000)⟩, ⟨169, true, (2679/25000)⟩, ⟨16, true, (93051/1000000)⟩, ⟨679, true, (158991/1000000)⟩, ⟨167, true, (80157/500000)⟩, ⟨469, true, (371027/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 9, 118, 123, 83, 59], ⟨356, false, (29897/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [82, 10, 119, 124, 123, 58, 3], ⟨467, true, (26117/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [83, 11, 120, 125, 55, 106, 94], ⟨156, true, (273907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [82, 102, 39, 125, 34, 58, 23], ⟨278, true, (18659/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [83, 103, 40, 126, 122, 5, 19], ⟨678, true, (13613/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [83, 101, 48, 127, 38, 119], ⟨247, true, (73073/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [84, 102, 49, 128, 134, 80], ⟨127, false, (610681/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [85, 103, 50, 129, 35, 112, 108], ⟨378, true, (5849/40000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (5849/40000)⟩, ⟨127, false, (610681/1000000)⟩, ⟨247, true, (73073/500000)⟩, ⟨678, true, (13613/100000)⟩, ⟨278, true, (18659/100000)⟩, ⟨156, true, (273907/1000000)⟩, ⟨467, true, (26117/250000)⟩, ⟨356, false, (29897/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨378, true, (5849/40000)⟩, ⟨127, false, (610681/1000000)⟩, ⟨247, true, (73073/500000)⟩, ⟨678, true, (13613/100000)⟩, ⟨278, true, (18659/100000)⟩, ⟨156, true, (273907/1000000)⟩, ⟨467, true, (26117/250000)⟩, ⟨356, false, (29897/62500)⟩, ⟨69, true, (6131/50000)⟩, ⟨169, true, (2679/25000)⟩, ⟨679, true, (158991/1000000)⟩, ⟨167, true, (80157/500000)⟩, ⟨469, true, (371027/1000000)⟩, ⟨146, true, (385959/1000000)⟩, ⟨368, true, (2243/15625)⟩, ⟨234, true, (144211/1000000)⟩, ⟨59, true, (2394/15625)⟩, ⟨356, true, (15899/50000)⟩, ⟨279, true, (83297/250000)⟩, ⟨127, true, (19311/62500)⟩, ⟨259, true, (15709/40000)⟩, ⟨245, true, (32011/100000)⟩, ⟨239, true, (297031/1000000)⟩, ⟨235, true, (346353/1000000)⟩, ⟨14, true, (84487/250000)⟩, ⟨39, true, (64263/200000)⟩, ⟨38, true, (155383/500000)⟩, ⟨25, true, (204251/500000)⟩, ⟨379, true, (19989/125000)⟩, ⟨168, true, (183227/1000000)⟩, ⟨178, true, (56577/500000)⟩, ⟨369, true, (111031/1000000)⟩, ⟨46, true, (7133/50000)⟩, ⟨367, true, (6599/50000)⟩, ⟨149, true, (53883/500000)⟩, ⟨139, true, (145799/1000000)⟩, ⟨129, true, (108473/1000000)⟩, ⟨347, true, (35281/250000)⟩, ⟨246, true, (130667/1000000)⟩, ⟨56, true, (111251/500000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨489, false, (7671382089/15625000000)⟩, ⟨148, false, (273835496159/500000000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨39, false, (11605078819/15625000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨25, false, (623891052199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨345, true, (42597/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (224882836623/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 19, 22, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 40, 42, 43, 47, 53, 56, 57, 59, 60, 62, 65, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 128, 129, 130, 131, 133, 135, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 13, 82, 38, 20, 70, 67], ⟨569, true, (22739/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 70, 20, 3, 86, 35], ⟨479, true, (93277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 71, 21, 4, 22, 72, 69], ⟨579, true, (62691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 15, 83, 41, 99, 27, 93], ⟨16, true, (119399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 2, 22, 6, 100, 28, 94], ⟨17, true, (9379/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [53, 4, 85, 89, 26, 90], ⟨246, true, (136187/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [54, 5, 86, 90, 55, 73], ⟨156, false, (557343/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [8, 18, 88, 89, 22, 85, 44], ⟨346, true, (52471/250000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (52471/250000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨246, true, (136187/1000000)⟩, ⟨17, true, (9379/50000)⟩, ⟨16, true, (119399/1000000)⟩, ⟨579, true, (62691/500000)⟩, ⟨479, true, (93277/1000000)⟩, ⟨569, true, (22739/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 74, 41, 83, 34, 61, 97], ⟨78, false, (95297/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [16, 75, 42, 84, 54, 40], ⟨379, false, (50207/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [17, 76, 43, 85, 86, 15], ⟨157, true, (21203/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [18, 77, 44, 86, 46, 78, 20], ⟨179, true, (53009/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [57, 9, 40, 87, 89, 83, 80], ⟨478, true, (58989/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 77, 11, 0, 26, 42, 22], ⟨167, true, (87211/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 78, 11, 79, 108, 40, 39], ⟨37, true, (380621/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [56, 79, 12, 80, 54, 104, 23], ⟨67, true, (121227/1000000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (121227/1000000)⟩, ⟨37, true, (380621/1000000)⟩, ⟨167, true, (87211/500000)⟩, ⟨478, true, (58989/500000)⟩, ⟨179, true, (53009/500000)⟩, ⟨157, true, (21203/125000)⟩, ⟨379, false, (50207/125000)⟩, ⟨78, false, (95297/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [57, 80, 13, 81, 39, 102, 38], ⟨237, true, (87069/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 81, 14, 82, 34, 31, 48], ⟨367, true, (486/3125)⟩⟩, ⟨.polynomial 60, [2, 84], ⟨35, true, (721077/1000000)⟩⟩, ⟨.polynomial 61, [100, 25], ⟨124, true, (352159/500000)⟩⟩, ⟨.polynomial 62, [101, 26], ⟨249, true, (352159/500000)⟩⟩, ⟨.polynomial 63, [116, 53, 15], ⟨24, true, (371847/1000000)⟩⟩, ⟨.polynomial 64, [115, 54, 14], ⟨34, true, (55693/125000)⟩⟩, ⟨.polynomial 65, [116, 19, 97], ⟨13, true, (305399/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (305399/1000000)⟩, ⟨34, true, (55693/125000)⟩, ⟨24, true, (371847/1000000)⟩, ⟨249, true, (352159/500000)⟩, ⟨124, true, (352159/500000)⟩, ⟨35, true, (721077/1000000)⟩, ⟨367, true, (486/3125)⟩, ⟨237, true, (87069/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [117, 113, 38], ⟨38, true, (20597/62500)⟩⟩, ⟨.polynomial 66, [117, 20, 94], ⟨14, true, (18679/50000)⟩⟩, ⟨.polynomial 67, [9, 109, 101], ⟨235, true, (180069/500000)⟩⟩, ⟨.polynomial 1, [29, 110, 99], ⟨245, true, (166073/500000)⟩⟩, ⟨.polynomial 68, [112, 110, 33], ⟨125, true, (459907/1000000)⟩⟩, ⟨.polynomial 69, [112, 33, 94], ⟨258, true, (37259/100000)⟩⟩, ⟨.polynomial 2, [114, 110, 29], ⟨259, true, (41339/100000)⟩⟩, ⟨.polynomial 70, [112, 111, 41], ⟨279, true, (344991/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (344991/1000000)⟩, ⟨259, true, (41339/100000)⟩, ⟨258, true, (37259/100000)⟩, ⟨125, true, (459907/1000000)⟩, ⟨245, true, (166073/500000)⟩, ⟨235, true, (180069/500000)⟩, ⟨14, true, (18679/50000)⟩, ⟨38, true, (20597/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨279, true, (344991/1000000)⟩, ⟨259, true, (41339/100000)⟩, ⟨258, true, (37259/100000)⟩, ⟨125, true, (459907/1000000)⟩, ⟨245, true, (166073/500000)⟩, ⟨235, true, (180069/500000)⟩, ⟨14, true, (18679/50000)⟩, ⟨38, true, (20597/62500)⟩, ⟨13, true, (305399/1000000)⟩, ⟨34, true, (55693/125000)⟩, ⟨24, true, (371847/1000000)⟩, ⟨249, true, (352159/500000)⟩, ⟨124, true, (352159/500000)⟩, ⟨35, true, (721077/1000000)⟩, ⟨367, true, (486/3125)⟩, ⟨37, true, (380621/1000000)⟩, ⟨167, true, (87211/500000)⟩, ⟨478, true, (58989/500000)⟩, ⟨179, true, (53009/500000)⟩, ⟨157, true, (21203/125000)⟩, ⟨379, false, (50207/125000)⟩, ⟨78, false, (95297/250000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨17, true, (9379/50000)⟩, ⟨16, true, (119399/1000000)⟩, ⟨579, true, (62691/500000)⟩, ⟨378, true, (5849/40000)⟩, ⟨127, false, (610681/1000000)⟩, ⟨678, true, (13613/100000)⟩, ⟨356, false, (29897/62500)⟩, ⟨169, true, (2679/25000)⟩, ⟨234, true, (144211/1000000)⟩, ⟨59, true, (2394/15625)⟩, ⟨25, true, (204251/500000)⟩, ⟨178, true, (56577/500000)⟩, ⟨46, true, (7133/50000)⟩, ⟨149, true, (53883/500000)⟩, ⟨129, true, (108473/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨489, false, (7671382089/15625000000)⟩, ⟨148, false, (273835496159/500000000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨39, false, (11605078819/15625000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨25, false, (623891052199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨345, true, (42597/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (224882836623/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 32, 33, 35, 39, 41, 47, 48, 59, 62, 64, 66, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [72, 14, 64], ⟨356, true, (4269/12500)⟩⟩, ⟨.polynomial 72, [67, 18, 35], ⟨148, true, (81033/250000)⟩⟩, ⟨.polynomial 73, [66, 65, 30], ⟨568, true, (32213/100000)⟩⟩, ⟨.polynomial 74, [16, 87, 11, 35, 58], ⟨15, true, (153289/1000000)⟩⟩, ⟨.polynomial 4, [17, 87, 91, 89, 60], ⟨56, true, (22777/100000)⟩⟩, ⟨.polynomial 6, [9, 82, 16, 85, 51], ⟨246, true, (139189/1000000)⟩⟩, ⟨.polynomial 75, [18, 83, 0, 43, 54], ⟨126, true, (18681/200000)⟩⟩, ⟨.polynomial 7, [20, 81, 14, 83, 66], ⟨358, true, (80477/500000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (80477/500000)⟩, ⟨126, true, (18681/200000)⟩, ⟨246, true, (139189/1000000)⟩, ⟨56, true, (22777/100000)⟩, ⟨15, true, (153289/1000000)⟩, ⟨568, true, (32213/100000)⟩, ⟨148, true, (81033/250000)⟩, ⟨356, true, (4269/12500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [16, 0, 15, 81, 66], ⟨138, true, (4641/15625)⟩⟩, ⟨.polynomial 9, [19, 75, 95, 21, 62], ⟨247, true, (148329/1000000)⟩⟩, ⟨.polynomial 77, [0, 46, 21, 76, 59], ⟨479, true, (18933/200000)⟩⟩, ⟨.polynomial 78, [24, 75, 6, 83, 40], ⟨57, true, (23059/125000)⟩⟩, ⟨.polynomial 79, [84, 9, 4, 76, 41], ⟨578, true, (93919/1000000)⟩⟩, ⟨.polynomial 13, [102, 49, 97, 25, 66], ⟨129, true, (111931/1000000)⟩⟩, ⟨.polynomial 14, [22, 79, 98, 87, 66], ⟨139, true, (30037/200000)⟩⟩, ⟨.polynomial 17, [26, 80, 1, 82, 61], ⟨149, true, (6851/62500)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (6851/62500)⟩, ⟨139, true, (30037/200000)⟩, ⟨129, true, (111931/1000000)⟩, ⟨578, true, (93919/1000000)⟩, ⟨57, true, (23059/125000)⟩, ⟨479, true, (18933/200000)⟩, ⟨247, true, (148329/1000000)⟩, ⟨138, true, (4641/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [96, 23, 13, 106, 18, 103, 74], ⟨268, true, (114821/1000000)⟩⟩, ⟨.polynomial 18, [22, 103, 89, 27, 96, 26, 71], ⟨237, true, (189851/1000000)⟩⟩, ⟨.polynomial 81, [2, 106, 4, 53, 29, 42, 67], ⟨69, true, (16011/125000)⟩⟩, ⟨.polynomial 20, [94, 102, 17, 106, 93, 43, 61], ⟨46, true, (76649/500000)⟩⟩, ⟨.polynomial 82, [88, 35, 12, 106, 94, 8, 41], ⟨345, true, (11071/62500)⟩⟩, ⟨.polynomial 83, [19, 36, 12, 107, 95, 44, 66], ⟨78, true, (199799/1000000)⟩⟩, ⟨.polynomial 22, [102, 104, 99, 107, 23, 105, 82], ⟨569, true, (29187/125000)⟩⟩, ⟨.polynomial 23, [101, 105, 23, 106, 100, 1, 83], ⟨679, true, (170077/1000000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (170077/1000000)⟩, ⟨569, true, (29187/125000)⟩, ⟨78, true, (199799/1000000)⟩, ⟨345, true, (11071/62500)⟩, ⟨46, true, (76649/500000)⟩, ⟨69, true, (16011/125000)⟩, ⟨237, true, (189851/1000000)⟩, ⟨268, true, (114821/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [95, 35, 54, 55, 9, 18, 73], ⟨369, true, (29583/250000)⟩⟩, ⟨.polynomial 26, [112, 27, 108, 30, 32, 105, 86], ⟨368, true, (39587/250000)⟩⟩, ⟨.polynomial 27, [32, 105, 92, 59, 112, 29, 76], ⟨17, true, (96729/500000)⟩⟩, ⟨.polynomial 84, [40, 44, 19, 113, 34, 96, 78], ⟨347, true, (173753/1000000)⟩⟩, ⟨.polynomial 35, [101, 111, 24, 2, 36, 25, 86], ⟨168, true, (214941/1000000)⟩⟩, ⟨.polynomial 85, [102, 91, 94, 55, 14, 16, 72], ⟨178, true, (30097/250000)⟩⟩, ⟨.polynomial 86, [40, 48, 36, 30, 119, 19, 79], ⟨79, true, (205751/1000000)⟩⟩, ⟨.polynomial 87, [40, 93, 105, 0, 38, 20, 51], ⟨48, true, (28559/125000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (28559/125000)⟩, ⟨79, true, (205751/1000000)⟩, ⟨178, true, (30097/250000)⟩, ⟨168, true, (214941/1000000)⟩, ⟨347, true, (173753/1000000)⟩, ⟨17, true, (96729/500000)⟩, ⟨368, true, (39587/250000)⟩, ⟨369, true, (29583/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨48, true, (28559/125000)⟩, ⟨79, true, (205751/1000000)⟩, ⟨178, true, (30097/250000)⟩, ⟨168, true, (214941/1000000)⟩, ⟨347, true, (173753/1000000)⟩, ⟨17, true, (96729/500000)⟩, ⟨368, true, (39587/250000)⟩, ⟨369, true, (29583/250000)⟩, ⟨679, true, (170077/1000000)⟩, ⟨569, true, (29187/125000)⟩, ⟨78, true, (199799/1000000)⟩, ⟨345, true, (11071/62500)⟩, ⟨46, true, (76649/500000)⟩, ⟨69, true, (16011/125000)⟩, ⟨237, true, (189851/1000000)⟩, ⟨268, true, (114821/1000000)⟩, ⟨149, true, (6851/62500)⟩, ⟨139, true, (30037/200000)⟩, ⟨129, true, (111931/1000000)⟩, ⟨578, true, (93919/1000000)⟩, ⟨57, true, (23059/125000)⟩, ⟨479, true, (18933/200000)⟩, ⟨247, true, (148329/1000000)⟩, ⟨358, true, (80477/500000)⟩, ⟨126, true, (18681/200000)⟩, ⟨246, true, (139189/1000000)⟩, ⟨56, true, (22777/100000)⟩, ⟨356, true, (4269/12500)⟩, ⟨38, true, (20597/62500)⟩, ⟨249, true, (352159/500000)⟩, ⟨124, true, (352159/500000)⟩, ⟨35, true, (721077/1000000)⟩, ⟨367, true, (486/3125)⟩, ⟨37, true, (380621/1000000)⟩, ⟨167, true, (87211/500000)⟩, ⟨478, true, (58989/500000)⟩, ⟨157, true, (21203/125000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨16, true, (119399/1000000)⟩, ⟨579, true, (62691/500000)⟩, ⟨127, false, (610681/1000000)⟩, ⟨678, true, (13613/100000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨489, false, (7671382089/15625000000)⟩, ⟨148, false, (273835496159/500000000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 31, 39, 43, 44, 45, 46, 47, 48, 49, 51, 54, 56, 57, 59, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [31, 64, 23, 1, 28, 39, 55], ⟨379, true, (188123/1000000)⟩⟩, ⟨.polynomial 37, [88, 13, 26], ⟨24, true, (385487/1000000)⟩⟩, ⟨.polynomial 40, [63, 22, 75], ⟨37, false, (27607/50000)⟩⟩, ⟨.polynomial 42, [89, 86, 9], ⟨38, true, (86087/250000)⟩⟩, ⟨.polynomial 43, [90, 17, 11], ⟨39, true, (16971/50000)⟩⟩, ⟨.polynomial 44, [90, 10, 72], ⟨14, true, (189729/500000)⟩⟩, ⟨.polynomial 45, [91, 7, 27], ⟨49, true, (49177/125000)⟩⟩, ⟨.polynomial 89, [27, 17, 26], ⟨58, true, (47819/100000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (47819/100000)⟩, ⟨49, true, (49177/125000)⟩, ⟨14, true, (189729/500000)⟩, ⟨39, true, (16971/50000)⟩, ⟨38, true, (86087/250000)⟩, ⟨37, false, (27607/50000)⟩, ⟨24, true, (385487/1000000)⟩, ⟨379, true, (188123/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [22, 87, 81], ⟨235, true, (375851/1000000)⟩⟩, ⟨.polynomial 48, [31, 88, 79], ⟨245, true, (334329/1000000)⟩⟩, ⟨.polynomial 49, [90, 87, 19], ⟨259, true, (52437/125000)⟩⟩, ⟨.polynomial 51, [35, 89, 45], ⟨127, true, (360827/1000000)⟩⟩, ⟨.polynomial 52, [90, 89, 20], ⟨279, true, (356077/1000000)⟩⟩, ⟨.polynomial 90, [86, 12, 52], ⟨359, true, (81301/200000)⟩⟩, ⟨.polynomial 54, [81, 49, 16], ⟨148, true, (165683/500000)⟩⟩, ⟨.polynomial 91, [50, 36, 79], ⟨489, true, (305643/1000000)⟩⟩]
def state19 : List Endpoint := [⟨489, true, (305643/1000000)⟩, ⟨148, true, (165683/500000)⟩, ⟨359, true, (81301/200000)⟩, ⟨279, true, (356077/1000000)⟩, ⟨127, true, (360827/1000000)⟩, ⟨259, true, (52437/125000)⟩, ⟨245, true, (334329/1000000)⟩, ⟨235, true, (375851/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 92, [52, 35, 18], ⟨158, true, (383931/1000000)⟩⟩, ⟨.polynomial 55, [82, 36, 58], ⟨568, true, (323049/1000000)⟩⟩, ⟨.polynomial 93, [37, 57, 82], ⟨589, true, (312301/1000000)⟩⟩, ⟨.polynomial 58, [15, 16], ⟨378, true, (79247/500000)⟩⟩, ⟨.polynomial 94, [53, 79], ⟨78, true, (202751/1000000)⟩⟩, ⟨.polynomial 95, [15, 79], ⟨15, true, (331/2000)⟩⟩, ⟨.polynomial 59, [13, 76], ⟨234, true, (156493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 38, 106, 110, 17, 53, 8], ⟨146, true, (83497/200000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (83497/200000)⟩, ⟨234, true, (156493/1000000)⟩, ⟨15, true, (331/2000)⟩, ⟨78, true, (202751/1000000)⟩, ⟨378, true, (79247/500000)⟩, ⟨589, true, (312301/1000000)⟩, ⟨568, true, (323049/1000000)⟩, ⟨158, true, (383931/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 39, 107, 111, 17, 53, 8], ⟨469, true, (203323/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 40, 108, 112, 30, 13, 27], ⟨167, true, (93127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [89, 41, 109, 113, 27, 13, 90], ⟨679, true, (86567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [88, 54, 53, 113, 23, 50], ⟨368, true, (79899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 55, 54, 114, 112, 45, 94], ⟨169, true, (1087/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 101, 67, 115, 29, 104, 14], ⟨468, true, (155109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [89, 2, 113, 116, 89], ⟨36, false, (45053/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [90, 3, 114, 117, 62, 23], ⟨56, true, (233299/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (233299/1000000)⟩, ⟨36, false, (45053/200000)⟩, ⟨468, true, (155109/1000000)⟩, ⟨169, true, (1087/10000)⟩, ⟨368, true, (79899/500000)⟩, ⟨679, true, (86567/500000)⟩, ⟨167, true, (93127/500000)⟩, ⟨469, true, (203323/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [91, 4, 115, 118, 93, 55], ⟨356, false, (118881/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 5, 116, 119, 118, 37, 68], ⟨467, true, (3549/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [93, 6, 117, 120, 12, 108, 17], ⟨156, true, (292239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [93, 105, 55, 120, 118, 5, 17], ⟨678, true, (149953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [93, 103, 41, 121, 34, 66], ⟨247, true, (150209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [90, 13, 61, 62, 90], ⟨126, false, (304113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [91, 14, 62, 63, 27, 106, 104], ⟨569, true, (251351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [92, 106, 27, 2, 68, 55], ⟨479, true, (95223/1000000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (95223/1000000)⟩, ⟨569, true, (251351/1000000)⟩, ⟨126, false, (304113/1000000)⟩, ⟨247, true, (150209/1000000)⟩, ⟨678, true, (149953/1000000)⟩, ⟨156, true, (292239/1000000)⟩, ⟨467, true, (3549/31250)⟩, ⟨356, false, (118881/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (95223/1000000)⟩, ⟨569, true, (251351/1000000)⟩, ⟨126, false, (304113/1000000)⟩, ⟨247, true, (150209/1000000)⟩, ⟨678, true, (149953/1000000)⟩, ⟨156, true, (292239/1000000)⟩, ⟨467, true, (3549/31250)⟩, ⟨356, false, (118881/250000)⟩, ⟨56, true, (233299/1000000)⟩, ⟨36, false, (45053/200000)⟩, ⟨169, true, (1087/10000)⟩, ⟨368, true, (79899/500000)⟩, ⟨679, true, (86567/500000)⟩, ⟨167, true, (93127/500000)⟩, ⟨469, true, (203323/500000)⟩, ⟨146, true, (83497/200000)⟩, ⟨234, true, (156493/1000000)⟩, ⟨78, true, (202751/1000000)⟩, ⟨378, true, (79247/500000)⟩, ⟨589, true, (312301/1000000)⟩, ⟨568, true, (323049/1000000)⟩, ⟨489, true, (305643/1000000)⟩, ⟨359, true, (81301/200000)⟩, ⟨279, true, (356077/1000000)⟩, ⟨245, true, (334329/1000000)⟩, ⟨235, true, (375851/1000000)⟩, ⟨14, true, (189729/500000)⟩, ⟨39, true, (16971/50000)⟩, ⟨38, true, (86087/250000)⟩, ⟨379, true, (188123/1000000)⟩, ⟨178, true, (30097/250000)⟩, ⟨168, true, (214941/1000000)⟩, ⟨347, true, (173753/1000000)⟩, ⟨369, true, (29583/250000)⟩, ⟨345, true, (11071/62500)⟩, ⟨46, true, (76649/500000)⟩, ⟨69, true, (16011/125000)⟩, ⟨149, true, (6851/62500)⟩, ⟨139, true, (30037/200000)⟩, ⟨129, true, (111931/1000000)⟩, ⟨358, true, (80477/500000)⟩, ⟨246, true, (139189/1000000)⟩, ⟨356, true, (4269/12500)⟩, ⟨249, true, (352159/500000)⟩, ⟨124, true, (352159/500000)⟩, ⟨35, true, (721077/1000000)⟩, ⟨367, true, (486/3125)⟩, ⟨156, false, (557343/1000000)⟩, ⟨127, false, (610681/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨489, false, (7671382089/15625000000)⟩, ⟨148, false, (273835496159/500000000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 27, 30, 31, 34, 35, 36, 39, 42, 43, 44, 47, 51, 52, 53, 56, 57, 58, 63, 65, 67, 69, 70, 71, 72, 77, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [59, 14, 84, 41, 95, 26, 91], ⟨16, true, (123873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [60, 15, 85, 42, 45, 40], ⟨126, true, (93963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 2, 25, 5, 97, 28, 93], ⟨17, true, (105603/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [60, 4, 87, 90, 27, 46], ⟨246, true, (69741/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [61, 5, 88, 91, 64, 82, 41], ⟨146, false, (593959/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [53, 18, 90, 3, 21, 88, 37], ⟨346, true, (112379/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [13, 78, 52, 86, 74, 15], ⟨37, false, (34323/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 79, 53, 87, 52, 15], ⟨57, true, (3733/20000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (3733/20000)⟩, ⟨37, false, (34323/62500)⟩, ⟨346, true, (112379/500000)⟩, ⟨146, false, (593959/1000000)⟩, ⟨246, true, (69741/500000)⟩, ⟨17, true, (105603/500000)⟩, ⟨126, true, (93963/1000000)⟩, ⟨16, true, (123873/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 80, 54, 88, 36, 70, 98], ⟨78, false, (186207/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [16, 81, 55, 89, 16], ⟨367, false, (72381/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [17, 82, 56, 90, 64, 43], ⟨379, false, (199249/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [18, 83, 57, 91, 92, 16], ⟨157, true, (87109/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [19, 84, 58, 92, 52, 32], ⟨578, true, (47329/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [20, 85, 59, 93, 35, 14], ⟨579, true, (128659/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [21, 86, 60, 94, 52, 87, 24], ⟨179, true, (53627/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [69, 1, 44, 95, 97, 91, 36], ⟨478, true, (30389/250000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (30389/250000)⟩, ⟨179, true, (53627/500000)⟩, ⟨579, true, (128659/1000000)⟩, ⟨578, true, (47329/500000)⟩, ⟨157, true, (87109/500000)⟩, ⟨379, false, (199249/500000)⟩, ⟨367, false, (72381/250000)⟩, ⟨78, false, (186207/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [11, 29, 22, 90, 60, 12], ⟨247, true, (39127/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [12, 30, 23, 91, 77, 19], ⟨127, false, (304519/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [70, 48, 2, 92, 93, 91, 37], ⟨579, true, (130239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [70, 90, 19, 3, 34, 50, 29], ⟨167, true, (37559/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [70, 91, 1, 7, 65, 48, 47], ⟨37, true, (102087/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [71, 92, 2, 8, 29, 111, 57], ⟨67, true, (124223/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [72, 93, 3, 9, 64, 33, 55], ⟨367, true, (6729/40000)⟩⟩, ⟨.polynomial 60, [1, 95], ⟨35, true, (724073/1000000)⟩⟩]
def state25 : List Endpoint := [⟨35, true, (724073/1000000)⟩, ⟨367, true, (6729/40000)⟩, ⟨67, true, (124223/1000000)⟩, ⟨37, true, (102087/250000)⟩, ⟨167, true, (37559/200000)⟩, ⟨579, true, (130239/1000000)⟩, ⟨127, false, (304519/500000)⟩, ⟨247, true, (39127/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨35, true, (724073/1000000)⟩, ⟨367, true, (6729/40000)⟩, ⟨67, true, (124223/1000000)⟩, ⟨37, true, (102087/250000)⟩, ⟨167, true, (37559/200000)⟩, ⟨579, true, (130239/1000000)⟩, ⟨127, false, (304519/500000)⟩, ⟨247, true, (39127/250000)⟩, ⟨478, true, (30389/250000)⟩, ⟨179, true, (53627/500000)⟩, ⟨578, true, (47329/500000)⟩, ⟨157, true, (87109/500000)⟩, ⟨379, false, (199249/500000)⟩, ⟨367, false, (72381/250000)⟩, ⟨78, false, (186207/500000)⟩, ⟨57, true, (3733/20000)⟩, ⟨37, false, (34323/62500)⟩, ⟨346, true, (112379/500000)⟩, ⟨146, false, (593959/1000000)⟩, ⟨246, true, (69741/500000)⟩, ⟨17, true, (105603/500000)⟩, ⟨16, true, (123873/1000000)⟩, ⟨569, true, (251351/1000000)⟩, ⟨678, true, (149953/1000000)⟩, ⟨467, true, (3549/31250)⟩, ⟨356, false, (118881/250000)⟩, ⟨169, true, (1087/10000)⟩, ⟨368, true, (79899/500000)⟩, ⟨679, true, (86567/500000)⟩, ⟨469, true, (203323/500000)⟩, ⟨78, true, (202751/1000000)⟩, ⟨378, true, (79247/500000)⟩, ⟨235, true, (375851/1000000)⟩, ⟨178, true, (30097/250000)⟩, ⟨345, true, (11071/62500)⟩, ⟨46, true, (76649/500000)⟩, ⟨149, true, (6851/62500)⟩, ⟨129, true, (111931/1000000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (77253155781/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 30, 31, 34, 35, 36, 38, 41, 42, 49, 54, 58, 59, 61, 63, 71, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 61, [73, 24], ⟨124, true, (356709/500000)⟩⟩, ⟨.polynomial 62, [74, 25], ⟨249, true, (356709/500000)⟩⟩, ⟨.polynomial 63, [84, 37, 21], ⟨24, true, (19289/50000)⟩⟩, ⟨.polynomial 96, [85, 5, 76], ⟨27, true, (310223/1000000)⟩⟩, ⟨.polynomial 64, [85, 39, 21], ⟨34, true, (29441/62500)⟩⟩, ⟨.polynomial 97, [61, 8, 73], ⟨57, false, (41033/125000)⟩⟩, ⟨.polynomial 65, [87, 27, 73], ⟨13, true, (309873/1000000)⟩⟩, ⟨.polynomial 0, [88, 85, 34], ⟨38, true, (172899/500000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (172899/500000)⟩, ⟨13, true, (309873/1000000)⟩, ⟨57, false, (41033/125000)⟩, ⟨34, true, (29441/62500)⟩, ⟨27, true, (310223/1000000)⟩, ⟨24, true, (19289/50000)⟩, ⟨249, true, (356709/500000)⟩, ⟨124, true, (356709/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [88, 28, 70], ⟨14, true, (198603/500000)⟩⟩, ⟨.polynomial 98, [24, 39, 19], ⟨58, true, (484059/1000000)⟩⟩, ⟨.polynomial 1, [17, 84, 75], ⟨245, true, (85627/250000)⟩⟩, ⟨.polynomial 2, [86, 83, 33], ⟨259, true, (437351/1000000)⟩⟩, ⟨.polynomial 70, [85, 84, 40], ⟨279, true, (179567/500000)⟩⟩, ⟨.polynomial 71, [81, 14, 73], ⟨356, true, (14169/40000)⟩⟩, ⟨.polynomial 99, [79, 38, 74], ⟨456, true, (18723/62500)⟩⟩, ⟨.polynomial 72, [77, 23, 48], ⟨148, true, (10467/31250)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (10467/31250)⟩, ⟨456, true, (18723/62500)⟩, ⟨356, true, (14169/40000)⟩, ⟨279, true, (179567/500000)⟩, ⟨259, true, (437351/1000000)⟩, ⟨245, true, (85627/250000)⟩, ⟨58, true, (484059/1000000)⟩, ⟨14, true, (198603/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [16, 94, 97, 6, 70], ⟨56, true, (14689/62500)⟩⟩, ⟨.polynomial 6, [6, 89, 15, 92, 62], ⟨246, true, (141803/1000000)⟩⟩, ⟨.polynomial 75, [17, 90, 0, 55, 65], ⟨126, true, (47641/500000)⟩⟩, ⟨.polynomial 7, [19, 89, 11, 53, 76], ⟨358, true, (83991/500000)⟩⟩, ⟨.polynomial 76, [13, 0, 12, 89, 76], ⟨138, true, (156119/500000)⟩⟩, ⟨.polynomial 100, [102, 1, 13, 7, 77], ⟨368, true, (83239/500000)⟩⟩, ⟨.polynomial 101, [21, 46, 4, 84, 40], ⟨247, true, (39653/250000)⟩⟩, ⟨.polynomial 77, [0, 59, 21, 85, 71], ⟨479, true, (24319/250000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (24319/250000)⟩, ⟨247, true, (39653/250000)⟩, ⟨368, true, (83239/500000)⟩, ⟨138, true, (156119/500000)⟩, ⟨358, true, (83991/500000)⟩, ⟨126, true, (47641/500000)⟩, ⟨246, true, (141803/1000000)⟩, ⟨56, true, (14689/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [24, 84, 7, 92, 49], ⟨57, true, (93787/500000)⟩⟩, ⟨.polynomial 102, [59, 85, 93, 10, 50], ⟨457, true, (9323/100000)⟩⟩, ⟨.polynomial 13, [109, 62, 105, 25, 78], ⟨129, true, (709/6250)⟩⟩, ⟨.polynomial 14, [20, 88, 106, 96, 78], ⟨139, true, (9433/62500)⟩⟩, ⟨.polynomial 103, [24, 96, 31, 102, 22], ⟨237, true, (203577/1000000)⟩⟩, ⟨.polynomial 104, [97, 52, 60, 89, 42], ⟨578, true, (49539/500000)⟩⟩, ⟨.polynomial 17, [28, 91, 3, 93, 75], ⟨149, true, (111041/1000000)⟩⟩, ⟨.polynomial 20, [102, 109, 15, 112, 101, 52, 72], ⟨46, true, (155571/1000000)⟩⟩]
def state29 : List Endpoint := [⟨46, true, (155571/1000000)⟩, ⟨149, true, (111041/1000000)⟩, ⟨578, true, (49539/500000)⟩, ⟨237, true, (203577/1000000)⟩, ⟨139, true, (9433/62500)⟩, ⟨129, true, (709/6250)⟩, ⟨457, true, (9323/100000)⟩, ⟨57, true, (93787/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [96, 35, 12, 112, 102, 7, 46], ⟨345, true, (190763/1000000)⟩⟩, ⟨.polynomial 83, [17, 36, 12, 113, 103, 53, 77], ⟨78, true, (219981/1000000)⟩⟩, ⟨.polynomial 23, [107, 111, 21, 112, 106, 0, 92], ⟨679, true, (35383/200000)⟩⟩, ⟨.polynomial 105, [102, 23, 61, 67, 7, 110, 81], ⟨369, true, (122663/1000000)⟩⟩, ⟨.polynomial 106, [67, 118, 2, 112, 28, 109, 52], ⟨268, true, (122653/1000000)⟩⟩, ⟨.polynomial 84, [37, 45, 17, 117, 29, 11, 87], ⟨347, true, (180651/1000000)⟩⟩, ⟨.polynomial 107, [35, 64, 29, 110, 121, 67, 86], ⟨69, true, (27113/200000)⟩⟩, ⟨.polynomial 85, [108, 98, 100, 70, 11, 9, 81], ⟨178, true, (123261/1000000)⟩⟩]
def state30 : List Endpoint := [⟨178, true, (123261/1000000)⟩, ⟨69, true, (27113/200000)⟩, ⟨347, true, (180651/1000000)⟩, ⟨268, true, (122653/1000000)⟩, ⟨369, true, (122663/1000000)⟩, ⟨679, true, (35383/200000)⟩, ⟨78, true, (219981/1000000)⟩, ⟨345, true, (190763/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨178, true, (123261/1000000)⟩, ⟨69, true, (27113/200000)⟩, ⟨347, true, (180651/1000000)⟩, ⟨268, true, (122653/1000000)⟩, ⟨369, true, (122663/1000000)⟩, ⟨679, true, (35383/200000)⟩, ⟨78, true, (219981/1000000)⟩, ⟨345, true, (190763/1000000)⟩, ⟨46, true, (155571/1000000)⟩, ⟨149, true, (111041/1000000)⟩, ⟨578, true, (49539/500000)⟩, ⟨237, true, (203577/1000000)⟩, ⟨139, true, (9433/62500)⟩, ⟨129, true, (709/6250)⟩, ⟨457, true, (9323/100000)⟩, ⟨57, true, (93787/500000)⟩, ⟨479, true, (24319/250000)⟩, ⟨247, true, (39653/250000)⟩, ⟨368, true, (83239/500000)⟩, ⟨358, true, (83991/500000)⟩, ⟨126, true, (47641/500000)⟩, ⟨246, true, (141803/1000000)⟩, ⟨56, true, (14689/62500)⟩, ⟨356, true, (14169/40000)⟩, ⟨279, true, (179567/500000)⟩, ⟨259, true, (437351/1000000)⟩, ⟨14, true, (198603/500000)⟩, ⟨38, true, (172899/500000)⟩, ⟨34, true, (29441/62500)⟩, ⟨24, true, (19289/50000)⟩, ⟨249, true, (356709/500000)⟩, ⟨124, true, (356709/500000)⟩, ⟨35, true, (724073/1000000)⟩, ⟨367, true, (6729/40000)⟩, ⟨167, true, (37559/200000)⟩, ⟨579, true, (130239/1000000)⟩, ⟨127, false, (304519/500000)⟩, ⟨478, true, (30389/250000)⟩, ⟨179, true, (53627/500000)⟩, ⟨157, true, (87109/500000)⟩, ⟨379, false, (199249/500000)⟩, ⟨17, true, (105603/500000)⟩, ⟨16, true, (123873/1000000)⟩, ⟨678, true, (149953/1000000)⟩, ⟨467, true, (3549/31250)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨13, false, (27988412641/50000000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 31, 32, 35, 37, 38, 39, 40, 41, 44, 45, 46, 48, 49, 51, 52, 60, 61, 63, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 86, [29, 38, 26, 24, 88, 16, 55], ⟨79, true, (112149/500000)⟩⟩, ⟨.polynomial 87, [29, 67, 77, 0, 28, 17, 41], ⟨48, true, (24669/100000)⟩⟩, ⟨.polynomial 88, [34, 68, 21, 1, 29, 37, 59], ⟨379, true, (199499/1000000)⟩⟩, ⟨.polynomial 40, [66, 18, 77], ⟨37, false, (274519/500000)⟩⟩, ⟨.polynomial 42, [90, 87, 22], ⟨38, true, (176239/500000)⟩⟩, ⟨.polynomial 43, [91, 6, 9], ⟨39, true, (87807/250000)⟩⟩, ⟨.polynomial 45, [91, 5, 22], ⟨49, true, (207287/500000)⟩⟩, ⟨.polynomial 89, [22, 13, 17], ⟨58, true, (506633/1000000)⟩⟩]
def state31 : List Endpoint := [⟨58, true, (506633/1000000)⟩, ⟨49, true, (207287/500000)⟩, ⟨39, true, (87807/250000)⟩, ⟨38, true, (176239/500000)⟩, ⟨37, false, (274519/500000)⟩, ⟨379, true, (199499/1000000)⟩, ⟨48, true, (24669/100000)⟩, ⟨79, true, (112149/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [19, 88, 82], ⟨235, true, (389577/1000000)⟩⟩, ⟨.polynomial 47, [91, 87, 13], ⟨239, true, (308663/1000000)⟩⟩, ⟨.polynomial 48, [27, 90, 24], ⟨245, true, (172421/500000)⟩⟩, ⟨.polynomial 51, [31, 90, 45], ⟨127, true, (376077/1000000)⟩⟩, ⟨.polynomial 52, [91, 90, 17], ⟨279, true, (72583/200000)⟩⟩, ⟨.polynomial 90, [87, 10, 48], ⟨359, true, (211369/500000)⟩⟩, ⟨.polynomial 108, [28, 58, 81], ⟨456, true, (149899/500000)⟩⟩, ⟨.polynomial 54, [84, 52, 15], ⟨148, true, (337817/1000000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (337817/1000000)⟩, ⟨456, true, (149899/500000)⟩, ⟨359, true, (211369/500000)⟩, ⟨279, true, (72583/200000)⟩, ⟨127, true, (376077/1000000)⟩, ⟨245, true, (172421/500000)⟩, ⟨239, true, (308663/1000000)⟩, ⟨235, true, (389577/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 91, [53, 32, 82], ⟨489, true, (38979/125000)⟩⟩, ⟨.polynomial 92, [56, 27, 17], ⟨158, true, (396557/1000000)⟩⟩, ⟨.polynomial 55, [85, 28, 61], ⟨568, true, (342031/1000000)⟩⟩, ⟨.polynomial 58, [14, 15], ⟨378, true, (32661/200000)⟩⟩, ⟨.polynomial 95, [46, 80], ⟨15, true, (173241/1000000)⟩⟩, ⟨.polynomial 59, [12, 77], ⟨234, true, (5069/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 25, 105, 109, 48, 53, 6], ⟨146, true, (428239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [88, 26, 106, 110, 16, 53, 6], ⟨469, true, (418819/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (418819/1000000)⟩, ⟨146, true, (428239/1000000)⟩, ⟨234, true, (5069/31250)⟩, ⟨15, true, (173241/1000000)⟩, ⟨378, true, (32661/200000)⟩, ⟨568, true, (342031/1000000)⟩, ⟨158, true, (396557/1000000)⟩, ⟨489, true, (38979/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [89, 27, 107, 111, 65, 12, 24], ⟨167, true, (98363/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [90, 28, 108, 112, 24, 12, 91], ⟨679, true, (181261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [89, 49, 48, 112, 21, 45], ⟨368, true, (16933/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 50, 49, 113, 111, 39, 95], ⟨169, true, (10941/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 101, 70, 114, 26, 104, 12], ⟨468, true, (19901/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [90, 2, 112, 115, 90], ⟨36, false, (215733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [91, 3, 113, 116, 62, 22], ⟨56, true, (47883/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [92, 4, 114, 117, 94, 50], ⟨356, false, (118539/250000)⟩⟩]
def state34 : List Endpoint := [⟨356, false, (118539/250000)⟩, ⟨56, true, (47883/200000)⟩, ⟨36, false, (215733/1000000)⟩, ⟨468, true, (19901/125000)⟩, ⟨169, true, (10941/100000)⟩, ⟨368, true, (16933/100000)⟩, ⟨679, true, (181261/1000000)⟩, ⟨167, true, (98363/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [93, 5, 115, 118, 117, 34, 69], ⟨467, true, (57803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [94, 6, 116, 119, 12, 108, 15], ⟨156, true, (11977/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [94, 48, 49, 119, 117, 5, 15], ⟨678, true, (3867/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [90, 12, 55, 56, 90], ⟨126, false, (58149/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [91, 13, 56, 57, 61, 106, 104], ⟨569, true, (264313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [92, 106, 25, 54, 67, 46], ⟨479, true, (97539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [92, 14, 116, 59, 126, 64, 122], ⟨16, true, (25157/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [93, 15, 117, 60, 70, 52], ⟨126, true, (9553/100000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (9553/100000)⟩, ⟨16, true, (25157/200000)⟩, ⟨479, true, (97539/1000000)⟩, ⟨569, true, (264313/1000000)⟩, ⟨126, false, (58149/200000)⟩, ⟨678, true, (3867/25000)⟩, ⟨156, true, (11977/40000)⟩, ⟨467, true, (57803/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨126, true, (9553/100000)⟩, ⟨16, true, (25157/200000)⟩, ⟨479, true, (97539/1000000)⟩, ⟨569, true, (264313/1000000)⟩, ⟨126, false, (58149/200000)⟩, ⟨678, true, (3867/25000)⟩, ⟨156, true, (11977/40000)⟩, ⟨467, true, (57803/500000)⟩, ⟨356, false, (118539/250000)⟩, ⟨56, true, (47883/200000)⟩, ⟨36, false, (215733/1000000)⟩, ⟨169, true, (10941/100000)⟩, ⟨368, true, (16933/100000)⟩, ⟨679, true, (181261/1000000)⟩, ⟨167, true, (98363/500000)⟩, ⟨469, true, (418819/1000000)⟩, ⟨234, true, (5069/31250)⟩, ⟨378, true, (32661/200000)⟩, ⟨568, true, (342031/1000000)⟩, ⟨489, true, (38979/125000)⟩, ⟨456, true, (149899/500000)⟩, ⟨359, true, (211369/500000)⟩, ⟨279, true, (72583/200000)⟩, ⟨245, true, (172421/500000)⟩, ⟨239, true, (308663/1000000)⟩, ⟨235, true, (389577/1000000)⟩, ⟨39, true, (87807/250000)⟩, ⟨38, true, (176239/500000)⟩, ⟨379, true, (199499/1000000)⟩, ⟨178, true, (123261/1000000)⟩, ⟨69, true, (27113/200000)⟩, ⟨347, true, (180651/1000000)⟩, ⟨369, true, (122663/1000000)⟩, ⟨78, true, (219981/1000000)⟩, ⟨345, true, (190763/1000000)⟩, ⟨46, true, (155571/1000000)⟩, ⟨149, true, (111041/1000000)⟩, ⟨139, true, (9433/62500)⟩, ⟨129, true, (709/6250)⟩, ⟨247, true, (39653/250000)⟩, ⟨358, true, (83991/500000)⟩, ⟨356, true, (14169/40000)⟩, ⟨14, true, (198603/500000)⟩, ⟨249, true, (356709/500000)⟩, ⟨124, true, (356709/500000)⟩, ⟨35, true, (724073/1000000)⟩, ⟨367, true, (6729/40000)⟩, ⟨127, false, (304519/500000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 23, 25, 26, 27, 29, 30, 31, 34, 35, 37, 40, 41, 42, 44, 46, 47, 48, 49, 52, 53, 57, 59, 63, 66, 70, 71, 72, 73, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 2, 22, 39, 89, 42, 85], ⟨17, true, (220941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [56, 4, 81, 84, 26, 25], ⟨236, true, (11721/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [57, 5, 82, 85, 25, 45], ⟨246, true, (35529/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [58, 6, 83, 86, 61, 77, 39], ⟨146, false, (74221/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [51, 18, 85, 4, 20, 83, 35], ⟨346, true, (46003/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [13, 74, 51, 81, 70, 15], ⟨37, false, (546489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 75, 52, 82, 51, 15], ⟨57, true, (11811/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 76, 53, 83, 34, 67, 91], ⟨78, false, (92431/250000)⟩⟩]
def state36 : List Endpoint := [⟨78, false, (92431/250000)⟩, ⟨57, true, (11811/62500)⟩, ⟨37, false, (546489/1000000)⟩, ⟨346, true, (46003/200000)⟩, ⟨146, false, (74221/125000)⟩, ⟨246, true, (35529/250000)⟩, ⟨236, true, (11721/125000)⟩, ⟨17, true, (220941/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [16, 77, 54, 84, 60, 40], ⟨379, false, (248/625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [17, 78, 55, 85, 43, 29], ⟨457, true, (96217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [18, 79, 56, 86, 87, 16], ⟨157, true, (17613/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [19, 80, 57, 87, 51, 29], ⟨578, true, (1563/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [20, 81, 58, 88, 33, 15], ⟨579, true, (33689/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [21, 82, 59, 89, 50, 83, 24], ⟨179, true, (5379/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [66, 1, 42, 90, 92, 87, 33], ⟨478, true, (122387/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [11, 29, 22, 86, 59, 12], ⟨247, true, (4029/25000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (4029/25000)⟩, ⟨478, true, (122387/1000000)⟩, ⟨179, true, (5379/50000)⟩, ⟨579, true, (33689/250000)⟩, ⟨578, true, (1563/15625)⟩, ⟨157, true, (17613/100000)⟩, ⟨457, true, (96217/1000000)⟩, ⟨379, false, (248/625)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [12, 30, 23, 87, 74, 20], ⟨127, false, (603909/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 85, 4, 5, 62, 44, 43], ⟨37, true, (41769/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [68, 86, 5, 6, 27, 102, 48], ⟨67, true, (25419/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 87, 6, 7, 60, 31, 51], ⟨367, true, (21967/125000)⟩⟩, ⟨.polynomial 60, [1, 89], ⟨35, true, (145389/200000)⟩⟩, ⟨.polynomial 61, [102, 28], ⟨124, true, (11179/15625)⟩⟩, ⟨.polynomial 62, [103, 29], ⟨249, true, (11179/15625)⟩⟩, ⟨.polynomial 63, [111, 58, 20], ⟨24, true, (390687/1000000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (390687/1000000)⟩, ⟨249, true, (11179/15625)⟩, ⟨124, true, (11179/15625)⟩, ⟨35, true, (145389/200000)⟩, ⟨367, true, (21967/125000)⟩, ⟨67, true, (25419/200000)⟩, ⟨37, true, (41769/100000)⟩, ⟨127, false, (603909/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 96, [112, 5, 105], ⟨27, true, (62619/200000)⟩⟩, ⟨.polynomial 64, [112, 60, 20], ⟨34, true, (239293/500000)⟩⟩, ⟨.polynomial 97, [91, 8, 102], ⟨57, false, (159461/500000)⟩⟩, ⟨.polynomial 65, [114, 28, 102], ⟨13, true, (62357/200000)⟩⟩, ⟨.polynomial 0, [115, 112, 40], ⟨38, true, (35533/100000)⟩⟩, ⟨.polynomial 66, [115, 28, 100], ⟨14, true, (406941/1000000)⟩⟩, ⟨.polynomial 98, [23, 63, 18], ⟨58, true, (508989/1000000)⟩⟩, ⟨.polynomial 109, [29, 111, 63], ⟨239, true, (309431/1000000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (309431/1000000)⟩, ⟨58, true, (508989/1000000)⟩, ⟨14, true, (406941/1000000)⟩, ⟨38, true, (35533/100000)⟩, ⟨13, true, (62357/200000)⟩, ⟨57, false, (159461/500000)⟩, ⟨34, true, (239293/500000)⟩, ⟨27, true, (62619/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨239, true, (309431/1000000)⟩, ⟨58, true, (508989/1000000)⟩, ⟨14, true, (406941/1000000)⟩, ⟨38, true, (35533/100000)⟩, ⟨13, true, (62357/200000)⟩, ⟨57, false, (159461/500000)⟩, ⟨34, true, (239293/500000)⟩, ⟨27, true, (62619/200000)⟩, ⟨24, true, (390687/1000000)⟩, ⟨249, true, (11179/15625)⟩, ⟨124, true, (11179/15625)⟩, ⟨35, true, (145389/200000)⟩, ⟨367, true, (21967/125000)⟩, ⟨37, true, (41769/100000)⟩, ⟨127, false, (603909/1000000)⟩, ⟨247, true, (4029/25000)⟩, ⟨478, true, (122387/1000000)⟩, ⟨179, true, (5379/50000)⟩, ⟨579, true, (33689/250000)⟩, ⟨578, true, (1563/15625)⟩, ⟨157, true, (17613/100000)⟩, ⟨457, true, (96217/1000000)⟩, ⟨379, false, (248/625)⟩, ⟨78, false, (92431/250000)⟩, ⟨37, false, (546489/1000000)⟩, ⟨146, false, (74221/125000)⟩, ⟨17, true, (220941/1000000)⟩, ⟨16, true, (25157/200000)⟩, ⟨569, true, (264313/1000000)⟩, ⟨678, true, (3867/25000)⟩, ⟨467, true, (57803/500000)⟩, ⟨356, false, (118539/250000)⟩, ⟨169, true, (10941/100000)⟩, ⟨679, true, (181261/1000000)⟩, ⟨167, true, (98363/500000)⟩, ⟨469, true, (418819/1000000)⟩, ⟨378, true, (32661/200000)⟩, ⟨235, true, (389577/1000000)⟩, ⟨379, true, (199499/1000000)⟩, ⟨178, true, (123261/1000000)⟩, ⟨345, true, (190763/1000000)⟩, ⟨149, true, (111041/1000000)⟩, ⟨129, true, (709/6250)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨134, false, (843043259933/1000000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 33, 35, 37, 39, 40, 43, 45, 46, 47, 49, 57, 60, 61, 66, 68, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 1, [15, 77, 21], ⟨245, true, (350377/1000000)⟩⟩, ⟨.polynomial 2, [79, 76, 29], ⟨259, true, (450313/1000000)⟩⟩, ⟨.polynomial 70, [78, 77, 35], ⟨279, true, (367261/1000000)⟩⟩, ⟨.polynomial 71, [74, 15, 67], ⟨356, true, (45217/125000)⟩⟩, ⟨.polynomial 110, [75, 42, 22], ⟨359, true, (85451/200000)⟩⟩, ⟨.polynomial 99, [26, 35, 69], ⟨456, true, (304823/1000000)⟩⟩, ⟨.polynomial 72, [72, 22, 45], ⟨148, true, (42331/125000)⟩⟩, ⟨.polynomial 73, [71, 26, 36], ⟨568, true, (5433/15625)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (5433/15625)⟩, ⟨148, true, (42331/125000)⟩, ⟨456, true, (304823/1000000)⟩, ⟨359, true, (85451/200000)⟩, ⟨356, true, (45217/125000)⟩, ⟨279, true, (367261/1000000)⟩, ⟨259, true, (450313/1000000)⟩, ⟨245, true, (350377/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 4, [19, 87, 90, 9, 67], ⟨56, true, (15027/62500)⟩⟩, ⟨.polynomial 111, [46, 84, 9, 87, 59], ⟨236, true, (93871/1000000)⟩⟩, ⟨.polynomial 6, [9, 85, 19, 88, 60], ⟨246, true, (143133/1000000)⟩⟩, ⟨.polynomial 75, [21, 86, 0, 53, 63], ⟨126, true, (3837/40000)⟩⟩, ⟨.polynomial 7, [23, 85, 15, 52, 73], ⟨358, true, (88431/500000)⟩⟩, ⟨.polynomial 76, [17, 0, 16, 85, 73], ⟨138, true, (8071/25000)⟩⟩, ⟨.polynomial 100, [96, 1, 17, 10, 74], ⟨368, true, (4369/25000)⟩⟩, ⟨.polynomial 101, [25, 45, 4, 81, 40], ⟨247, true, (40429/250000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (40429/250000)⟩, ⟨368, true, (4369/25000)⟩, ⟨138, true, (8071/25000)⟩, ⟨358, true, (88431/500000)⟩, ⟨126, true, (3837/40000)⟩, ⟨246, true, (143133/1000000)⟩, ⟨236, true, (93871/1000000)⟩, ⟨56, true, (15027/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 77, [0, 57, 25, 82, 69], ⟨479, true, (98159/1000000)⟩⟩, ⟨.polynomial 78, [28, 81, 8, 88, 48], ⟨57, true, (189739/1000000)⟩⟩, ⟨.polynomial 102, [58, 82, 89, 12, 49], ⟨457, true, (97203/1000000)⟩⟩, ⟨.polynomial 79, [90, 11, 6, 83, 50], ⟨578, true, (12861/125000)⟩⟩, ⟨.polynomial 112, [91, 48, 15, 84, 51], ⟨579, true, (67821/500000)⟩⟩, ⟨.polynomial 13, [105, 62, 101, 31, 78], ⟨129, true, (113917/1000000)⟩⟩, ⟨.polynomial 14, [26, 87, 102, 94, 78], ⟨139, true, (75623/500000)⟩⟩, ⟨.polynomial 103, [30, 94, 36, 100, 28], ⟨237, true, (106551/500000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (106551/500000)⟩, ⟨139, true, (75623/500000)⟩, ⟨129, true, (113917/1000000)⟩, ⟨579, true, (67821/500000)⟩, ⟨578, true, (12861/125000)⟩, ⟨457, true, (97203/1000000)⟩, ⟨57, true, (189739/1000000)⟩, ⟨479, true, (98159/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 17, [33, 89, 2, 91, 74], ⟨149, true, (55689/500000)⟩⟩, ⟨.polynomial 20, [99, 104, 18, 107, 98, 52, 71], ⟨46, true, (78203/500000)⟩⟩, ⟨.polynomial 82, [94, 39, 13, 107, 99, 8, 49], ⟨345, true, (197279/1000000)⟩⟩, ⟨.polynomial 83, [20, 40, 13, 108, 100, 53, 76], ⟨78, true, (227771/1000000)⟩⟩, ⟨.polynomial 105, [98, 26, 60, 65, 5, 106, 79], ⟨369, true, (63259/500000)⟩⟩, ⟨.polynomial 106, [65, 112, 1, 19, 32, 105, 53], ⟨268, true, (15923/125000)⟩⟩, ⟨.polynomial 113, [38, 101, 111, 67, 37, 3, 90], ⟨247, true, (161921/1000000)⟩⟩, ⟨.polynomial 84, [42, 47, 18, 112, 34, 12, 86], ⟨347, true, (93037/500000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (93037/500000)⟩, ⟨247, true, (161921/1000000)⟩, ⟨268, true, (15923/125000)⟩, ⟨369, true, (63259/500000)⟩, ⟨78, true, (227771/1000000)⟩, ⟨345, true, (197279/1000000)⟩, ⟨46, true, (78203/500000)⟩, ⟨149, true, (55689/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 107, [40, 64, 34, 107, 116, 67, 85], ⟨69, true, (138873/1000000)⟩⟩, ⟨.polynomial 85, [105, 96, 98, 69, 10, 13, 80], ⟨178, true, (24957/200000)⟩⟩, ⟨.polynomial 86, [42, 51, 36, 31, 118, 17, 87], ⟨79, true, (233057/1000000)⟩⟩, ⟨.polynomial 87, [41, 98, 108, 0, 38, 18, 57], ⟨48, true, (254691/1000000)⟩⟩, ⟨.polynomial 88, [47, 99, 23, 1, 39, 15, 91], ⟨379, true, (41753/200000)⟩⟩, ⟨.polynomial 42, [119, 116, 22], ⟨38, true, (9019/25000)⟩⟩, ⟨.polynomial 43, [120, 5, 9], ⟨39, true, (358391/1000000)⟩⟩, ⟨.polynomial 114, [120, 21, 20], ⟨45, true, (189971/500000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (189971/500000)⟩, ⟨39, true, (358391/1000000)⟩, ⟨38, true, (9019/25000)⟩, ⟨379, true, (41753/200000)⟩, ⟨48, true, (254691/1000000)⟩, ⟨79, true, (233057/1000000)⟩, ⟨178, true, (24957/200000)⟩, ⟨69, true, (138873/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨45, true, (189971/500000)⟩, ⟨39, true, (358391/1000000)⟩, ⟨38, true, (9019/25000)⟩, ⟨379, true, (41753/200000)⟩, ⟨48, true, (254691/1000000)⟩, ⟨79, true, (233057/1000000)⟩, ⟨178, true, (24957/200000)⟩, ⟨69, true, (138873/1000000)⟩, ⟨347, true, (93037/500000)⟩, ⟨247, true, (161921/1000000)⟩, ⟨268, true, (15923/125000)⟩, ⟨369, true, (63259/500000)⟩, ⟨78, true, (227771/1000000)⟩, ⟨345, true, (197279/1000000)⟩, ⟨46, true, (78203/500000)⟩, ⟨149, true, (55689/500000)⟩, ⟨237, true, (106551/500000)⟩, ⟨139, true, (75623/500000)⟩, ⟨129, true, (113917/1000000)⟩, ⟨579, true, (67821/500000)⟩, ⟨578, true, (12861/125000)⟩, ⟨457, true, (97203/1000000)⟩, ⟨57, true, (189739/1000000)⟩, ⟨479, true, (98159/1000000)⟩, ⟨358, true, (88431/500000)⟩, ⟨126, true, (3837/40000)⟩, ⟨246, true, (143133/1000000)⟩, ⟨236, true, (93871/1000000)⟩, ⟨56, true, (15027/62500)⟩, ⟨356, true, (45217/125000)⟩, ⟨279, true, (367261/1000000)⟩, ⟨259, true, (450313/1000000)⟩, ⟨14, true, (406941/1000000)⟩, ⟨249, true, (11179/15625)⟩, ⟨124, true, (11179/15625)⟩, ⟨35, true, (145389/200000)⟩, ⟨367, true, (21967/125000)⟩, ⟨127, false, (603909/1000000)⟩, ⟨478, true, (122387/1000000)⟩, ⟨157, true, (17613/100000)⟩, ⟨37, false, (546489/1000000)⟩, ⟨17, true, (220941/1000000)⟩, ⟨678, true, (3867/25000)⟩, ⟨467, true, (57803/500000)⟩, ⟨167, true, (98363/500000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨245, false, (955282617/1600000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155719390317/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 36, 37, 38, 42, 49, 50, 51, 52, 54, 56, 60, 64, 66, 69, 70, 74, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [82, 5, 23], ⟨49, true, (53027/125000)⟩⟩, ⟨.polynomial 89, [23, 13, 21], ⟨58, true, (260199/500000)⟩⟩, ⟨.polynomial 46, [18, 80, 74], ⟨235, true, (199551/500000)⟩⟩, ⟨.polynomial 47, [30, 79, 14], ⟨239, true, (313389/1000000)⟩⟩, ⟨.polynomial 48, [13, 82, 25], ⟨245, true, (88031/250000)⟩⟩, ⟨.polynomial 51, [30, 82, 49], ⟨127, true, (385651/1000000)⟩⟩, ⟨.polynomial 90, [78, 9, 25], ⟨359, true, (437407/1000000)⟩⟩, ⟨.polynomial 108, [28, 50, 72], ⟨456, true, (305809/1000000)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (305809/1000000)⟩, ⟨359, true, (437407/1000000)⟩, ⟨127, true, (385651/1000000)⟩, ⟨245, true, (88031/250000)⟩, ⟨239, true, (313389/1000000)⟩, ⟨235, true, (199551/500000)⟩, ⟨58, true, (260199/500000)⟩, ⟨49, true, (53027/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 54, [75, 46, 14], ⟨148, true, (85043/250000)⟩⟩, ⟨.polynomial 91, [47, 32, 73], ⟨489, true, (156773/500000)⟩⟩, ⟨.polynomial 92, [49, 30, 16], ⟨158, true, (403803/1000000)⟩⟩, ⟨.polynomial 55, [76, 31, 53], ⟨568, true, (43821/125000)⟩⟩, ⟨.polynomial 58, [14, 52], ⟨378, true, (168041/1000000)⟩⟩, ⟨.polynomial 95, [45, 72], ⟨15, true, (177487/1000000)⟩⟩, ⟨.polynomial 59, [11, 69], ⟨234, true, (83087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 25, 95, 99, 47, 49, 6], ⟨146, true, (216573/500000)⟩⟩]
def state46 : List Endpoint := [⟨146, true, (216573/500000)⟩, ⟨234, true, (83087/500000)⟩, ⟨15, true, (177487/1000000)⟩, ⟨378, true, (168041/1000000)⟩, ⟨568, true, (43821/125000)⟩, ⟨158, true, (403803/1000000)⟩, ⟨489, true, (156773/500000)⟩, ⟨148, true, (85043/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [79, 26, 96, 100, 15, 49, 6], ⟨469, true, (211901/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 27, 97, 101, 58, 11, 23], ⟨167, true, (40597/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [81, 28, 98, 102, 23, 48, 82], ⟨679, true, (185847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [80, 48, 47, 102, 81, 19], ⟨46, false, (151659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [81, 49, 48, 103, 22, 44], ⟨368, true, (22141/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 50, 49, 104, 25, 95, 90], ⟨468, true, (81751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 51, 50, 105, 103, 39, 88], ⟨169, true, (2747/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [83, 2, 103, 106, 83], ⟨36, false, (41587/200000)⟩⟩]
def state47 : List Endpoint := [⟨36, false, (41587/200000)⟩, ⟨169, true, (2747/25000)⟩, ⟨468, true, (81751/500000)⟩, ⟨368, true, (22141/125000)⟩, ⟨46, false, (151659/500000)⟩, ⟨679, true, (185847/1000000)⟩, ⟨167, true, (40597/200000)⟩, ⟨469, true, (211901/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [84, 3, 104, 107, 59, 22], ⟨56, true, (60663/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [85, 4, 105, 108, 86, 49], ⟨356, false, (472429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [86, 5, 106, 109, 108, 34, 64], ⟨467, true, (58411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [87, 6, 107, 110, 13, 100, 16], ⟨156, true, (75857/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [87, 49, 50, 110, 108, 6, 16], ⟨678, true, (78859/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [83, 13, 54, 55, 60, 97, 95], ⟨569, true, (272799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [84, 97, 24, 39, 63, 45], ⟨479, true, (98249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [84, 14, 107, 57, 116, 63, 112], ⟨16, true, (25367/200000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (25367/200000)⟩, ⟨479, true, (98249/1000000)⟩, ⟨569, true, (272799/1000000)⟩, ⟨678, true, (78859/500000)⟩, ⟨156, true, (75857/250000)⟩, ⟨467, true, (58411/500000)⟩, ⟨356, false, (472429/1000000)⟩, ⟨56, true, (60663/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [85, 15, 108, 58, 66, 50], ⟨126, true, (24001/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [86, 2, 63, 42, 118, 65, 114], ⟨17, true, (28327/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [85, 4, 110, 113, 31, 30], ⟨236, true, (47841/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [86, 5, 111, 114, 30, 68], ⟨246, true, (17921/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [87, 6, 112, 115, 90, 106, 51], ⟨146, false, (296861/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [74, 19, 114, 4, 22, 112, 45], ⟨346, true, (14637/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 103, 74, 110, 99, 14], ⟨37, false, (543919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 104, 75, 111, 74, 14], ⟨57, true, (190869/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (190869/1000000)⟩, ⟨37, false, (543919/1000000)⟩, ⟨346, true, (14637/62500)⟩, ⟨146, false, (296861/500000)⟩, ⟨246, true, (17921/125000)⟩, ⟨236, true, (47841/500000)⟩, ⟨17, true, (28327/125000)⟩, ⟨126, true, (24001/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨57, true, (190869/1000000)⟩, ⟨37, false, (543919/1000000)⟩, ⟨346, true, (14637/62500)⟩, ⟨146, false, (296861/500000)⟩, ⟨246, true, (17921/125000)⟩, ⟨236, true, (47841/500000)⟩, ⟨17, true, (28327/125000)⟩, ⟨16, true, (25367/200000)⟩, ⟨479, true, (98249/1000000)⟩, ⟨569, true, (272799/1000000)⟩, ⟨678, true, (78859/500000)⟩, ⟨156, true, (75857/250000)⟩, ⟨467, true, (58411/500000)⟩, ⟨356, false, (472429/1000000)⟩, ⟨56, true, (60663/250000)⟩, ⟨169, true, (2747/25000)⟩, ⟨368, true, (22141/125000)⟩, ⟨46, false, (151659/500000)⟩, ⟨679, true, (185847/1000000)⟩, ⟨167, true, (40597/200000)⟩, ⟨469, true, (211901/500000)⟩, ⟨378, true, (168041/1000000)⟩, ⟨568, true, (43821/125000)⟩, ⟨489, true, (156773/500000)⟩, ⟨456, true, (305809/1000000)⟩, ⟨359, true, (437407/1000000)⟩, ⟨235, true, (199551/500000)⟩, ⟨39, true, (358391/1000000)⟩, ⟨38, true, (9019/25000)⟩, ⟨379, true, (41753/200000)⟩, ⟨79, true, (233057/1000000)⟩, ⟨178, true, (24957/200000)⟩, ⟨69, true, (138873/1000000)⟩, ⟨347, true, (93037/500000)⟩, ⟨369, true, (63259/500000)⟩, ⟨78, true, (227771/1000000)⟩, ⟨345, true, (197279/1000000)⟩, ⟨46, true, (78203/500000)⟩, ⟨149, true, (55689/500000)⟩, ⟨139, true, (75623/500000)⟩, ⟨129, true, (113917/1000000)⟩, ⟨358, true, (88431/500000)⟩, ⟨356, true, (45217/125000)⟩, ⟨124, true, (11179/15625)⟩, ⟨35, true, (145389/200000)⟩, ⟨367, true, (21967/125000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 27, 28, 30, 32, 33, 37, 41, 42, 43, 45, 46, 47, 48, 51, 52, 53, 54, 55, 57, 58, 64, 69, 74, 75, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 65, 45, 71, 28, 56, 79], ⟨78, false, (45837/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [14, 66, 46, 72, 14], ⟨367, false, (286429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [15, 67, 47, 73, 52, 36], ⟨379, false, (4937/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [16, 68, 48, 74, 39, 27], ⟨457, true, (19807/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [17, 69, 49, 75, 76, 15], ⟨157, true, (88781/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [18, 70, 50, 76, 46, 27], ⟨578, true, (103827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [19, 71, 51, 77, 31, 15], ⟨579, true, (139807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [20, 72, 52, 78, 46, 73, 22], ⟨179, true, (26947/250000)⟩⟩]
def state50 : List Endpoint := [⟨179, true, (26947/250000)⟩, ⟨579, true, (139807/1000000)⟩, ⟨578, true, (103827/1000000)⟩, ⟨157, true, (88781/500000)⟩, ⟨457, true, (19807/200000)⟩, ⟨379, false, (4937/12500)⟩, ⟨367, false, (286429/1000000)⟩, ⟨78, false, (45837/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [58, 1, 37, 79, 81, 77, 31], ⟨478, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [12, 28, 21, 76, 52, 13], ⟨247, true, (163231/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 74, 3, 4, 54, 38, 37], ⟨37, true, (212201/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [59, 75, 4, 5, 25, 90, 43], ⟨67, true, (16079/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 76, 5, 6, 54, 28, 46], ⟨367, true, (181741/1000000)⟩⟩, ⟨.polynomial 60, [1, 78], ⟨35, true, (364241/500000)⟩⟩, ⟨.polynomial 61, [90, 26], ⟨124, true, (11198/15625)⟩⟩, ⟨.polynomial 62, [91, 27], ⟨249, true, (11198/15625)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (11198/15625)⟩, ⟨124, true, (11198/15625)⟩, ⟨35, true, (364241/500000)⟩, ⟨367, true, (181741/1000000)⟩, ⟨67, true, (16079/125000)⟩, ⟨37, true, (212201/500000)⟩, ⟨247, true, (163231/1000000)⟩, ⟨478, true, (122617/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [99, 53, 20], ⟨24, true, (196387/500000)⟩⟩, ⟨.polynomial 96, [100, 5, 93], ⟨27, true, (39329/125000)⟩⟩, ⟨.polynomial 64, [100, 55, 20], ⟨34, true, (241799/500000)⟩⟩, ⟨.polynomial 97, [80, 8, 90], ⟨57, false, (31221/100000)⟩⟩, ⟨.polynomial 65, [102, 27, 90], ⟨13, true, (62567/200000)⟩⟩, ⟨.polynomial 0, [103, 100, 37], ⟨38, true, (45391/125000)⟩⟩, ⟨.polynomial 66, [103, 28, 89], ⟨14, true, (51577/125000)⟩⟩, ⟨.polynomial 98, [23, 58, 17], ⟨58, true, (522467/1000000)⟩⟩]
def state52 : List Endpoint := [⟨58, true, (522467/1000000)⟩, ⟨14, true, (51577/125000)⟩, ⟨38, true, (45391/125000)⟩, ⟨13, true, (62567/200000)⟩, ⟨57, false, (31221/100000)⟩, ⟨34, true, (241799/500000)⟩, ⟨27, true, (39329/125000)⟩, ⟨24, true, (196387/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 109, [29, 99, 58], ⟨239, true, (197/625)⟩⟩, ⟨.polynomial 1, [15, 102, 21], ⟨245, true, (177633/500000)⟩⟩, ⟨.polynomial 2, [104, 101, 35], ⟨259, true, (458799/1000000)⟩⟩, ⟨.polynomial 70, [103, 102, 45], ⟨279, true, (371847/1000000)⟩⟩, ⟨.polynomial 115, [61, 57, 36], ⟨349, true, (15409/31250)⟩⟩, ⟨.polynomial 71, [100, 16, 94], ⟨356, true, (367741/1000000)⟩⟩, ⟨.polynomial 110, [101, 59, 23], ⟨359, true, (110393/250000)⟩⟩, ⟨.polynomial 99, [27, 43, 96], ⟨456, true, (308857/1000000)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (308857/1000000)⟩, ⟨359, true, (110393/250000)⟩, ⟨356, true, (367741/1000000)⟩, ⟨349, true, (15409/31250)⟩, ⟨279, true, (371847/1000000)⟩, ⟨259, true, (458799/1000000)⟩, ⟨245, true, (177633/500000)⟩, ⟨239, true, (197/625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 72, [99, 23, 63], ⟨148, true, (170201/500000)⟩⟩, ⟨.polynomial 116, [24, 41, 97], ⟨489, true, (156933/500000)⟩⟩, ⟨.polynomial 4, [20, 113, 116, 10, 94], ⟨56, true, (243353/1000000)⟩⟩, ⟨.polynomial 111, [61, 110, 10, 113, 87], ⟨236, true, (3837/40000)⟩⟩, ⟨.polynomial 6, [10, 111, 20, 114, 88], ⟨246, true, (143953/1000000)⟩⟩, ⟨.polynomial 75, [22, 112, 0, 77, 91], ⟨126, true, (96243/1000000)⟩⟩, ⟨.polynomial 117, [19, 8, 120, 74, 99], ⟨346, true, (118239/500000)⟩⟩, ⟨.polynomial 7, [25, 112, 17, 75, 101], ⟨358, true, (182083/1000000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (182083/1000000)⟩, ⟨346, true, (118239/500000)⟩, ⟨126, true, (96243/1000000)⟩, ⟨246, true, (143953/1000000)⟩, ⟨236, true, (3837/40000)⟩, ⟨56, true, (243353/1000000)⟩, ⟨489, true, (156933/500000)⟩, ⟨148, true, (170201/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨358, true, (182083/1000000)⟩, ⟨346, true, (118239/500000)⟩, ⟨126, true, (96243/1000000)⟩, ⟨246, true, (143953/1000000)⟩, ⟨236, true, (3837/40000)⟩, ⟨56, true, (243353/1000000)⟩, ⟨489, true, (156933/500000)⟩, ⟨148, true, (170201/500000)⟩, ⟨456, true, (308857/1000000)⟩, ⟨359, true, (110393/250000)⟩, ⟨356, true, (367741/1000000)⟩, ⟨349, true, (15409/31250)⟩, ⟨279, true, (371847/1000000)⟩, ⟨259, true, (458799/1000000)⟩, ⟨14, true, (51577/125000)⟩, ⟨38, true, (45391/125000)⟩, ⟨13, true, (62567/200000)⟩, ⟨57, false, (31221/100000)⟩, ⟨34, true, (241799/500000)⟩, ⟨27, true, (39329/125000)⟩, ⟨24, true, (196387/500000)⟩, ⟨249, true, (11198/15625)⟩, ⟨124, true, (11198/15625)⟩, ⟨35, true, (364241/500000)⟩, ⟨367, true, (181741/1000000)⟩, ⟨37, true, (212201/500000)⟩, ⟨478, true, (122617/1000000)⟩, ⟨179, true, (26947/250000)⟩, ⟨157, true, (88781/500000)⟩, ⟨379, false, (4937/12500)⟩, ⟨367, false, (286429/1000000)⟩, ⟨78, false, (45837/125000)⟩, ⟨37, false, (543919/1000000)⟩, ⟨146, false, (296861/500000)⟩, ⟨17, true, (28327/125000)⟩, ⟨16, true, (25367/200000)⟩, ⟨569, true, (272799/1000000)⟩, ⟨678, true, (78859/500000)⟩, ⟨467, true, (58411/500000)⟩, ⟨356, false, (472429/1000000)⟩, ⟨169, true, (2747/25000)⟩, ⟨46, false, (151659/500000)⟩, ⟨167, true, (40597/200000)⟩, ⟨469, true, (211901/500000)⟩, ⟨378, true, (168041/1000000)⟩, ⟨235, true, (199551/500000)⟩, ⟨79, true, (233057/1000000)⟩, ⟨69, true, (138873/1000000)⟩, ⟨345, true, (197279/1000000)⟩, ⟨149, true, (55689/500000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 35, 37, 38, 39, 41, 43, 46, 47, 49, 50, 52, 53, 55, 57, 59, 60, 61, 66, 70, 72, 76, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 100, [86, 0, 15, 10, 65], ⟨368, true, (90687/500000)⟩⟩, ⟨.polynomial 101, [23, 39, 4, 72, 34], ⟨247, true, (81781/500000)⟩⟩, ⟨.polynomial 77, [0, 51, 23, 73, 61], ⟨479, true, (98593/1000000)⟩⟩, ⟨.polynomial 78, [26, 72, 8, 78, 42], ⟨57, true, (19131/100000)⟩⟩, ⟨.polynomial 102, [52, 73, 79, 12, 43], ⟨457, true, (19927/200000)⟩⟩, ⟨.polynomial 112, [80, 41, 14, 74, 44], ⟨579, true, (140627/1000000)⟩⟩, ⟨.polynomial 13, [94, 55, 90, 28, 68], ⟨129, true, (114131/1000000)⟩⟩, ⟨.polynomial 14, [23, 77, 91, 83, 68], ⟨139, true, (7571/50000)⟩⟩]
def state55 : List Endpoint := [⟨139, true, (7571/50000)⟩, ⟨129, true, (114131/1000000)⟩, ⟨579, true, (140627/1000000)⟩, ⟨457, true, (19927/200000)⟩, ⟨57, true, (19131/100000)⟩, ⟨479, true, (98593/1000000)⟩, ⟨247, true, (81781/500000)⟩, ⟨368, true, (90687/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 103, [27, 83, 33, 89, 25], ⟨237, true, (11007/50000)⟩⟩, ⟨.polynomial 104, [84, 46, 53, 78, 39], ⟨578, true, (105769/1000000)⟩⟩, ⟨.polynomial 17, [31, 80, 3, 82, 66], ⟨149, true, (11157/100000)⟩⟩, ⟨.polynomial 20, [89, 94, 18, 97, 88, 46, 64], ⟨46, true, (156823/1000000)⟩⟩, ⟨.polynomial 118, [89, 59, 18, 98, 23, 95, 53], ⟨389, true, (144999/500000)⟩⟩, ⟨.polynomial 82, [86, 38, 13, 98, 90, 9, 44], ⟨345, true, (202333/1000000)⟩⟩, ⟨.polynomial 119, [91, 60, 20, 39, 1, 99, 69], ⟨78, true, (233373/1000000)⟩⟩, ⟨.polynomial 105, [89, 28, 55, 60, 7, 97, 72], ⟨369, true, (12913/100000)⟩⟩]
def state56 : List Endpoint := [⟨369, true, (12913/100000)⟩, ⟨78, true, (233373/1000000)⟩, ⟨345, true, (202333/1000000)⟩, ⟨389, true, (144999/500000)⟩, ⟨46, true, (156823/1000000)⟩, ⟨149, true, (11157/100000)⟩, ⟨578, true, (105769/1000000)⟩, ⟨237, true, (11007/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 106, [60, 103, 1, 20, 31, 96, 48], ⟨268, true, (131977/1000000)⟩⟩, ⟨.polynomial 120, [20, 92, 55, 62, 97, 3, 56], ⟨247, true, (166857/1000000)⟩⟩, ⟨.polynomial 84, [41, 44, 18, 103, 33, 13, 78], ⟨347, true, (303/1600)⟩⟩, ⟨.polynomial 107, [39, 59, 33, 98, 107, 62, 78], ⟨69, true, (28101/200000)⟩⟩, ⟨.polynomial 85, [96, 88, 90, 64, 12, 10, 74], ⟨178, true, (31519/250000)⟩⟩, ⟨.polynomial 86, [41, 48, 35, 33, 109, 18, 80], ⟨79, true, (238079/1000000)⟩⟩, ⟨.polynomial 87, [40, 90, 99, 0, 37, 19, 51], ⟨48, true, (260577/1000000)⟩⟩, ⟨.polynomial 88, [46, 91, 23, 1, 38, 17, 83], ⟨379, true, (215601/1000000)⟩⟩]
def state57 : List Endpoint := [⟨379, true, (215601/1000000)⟩, ⟨48, true, (260577/1000000)⟩, ⟨79, true, (238079/1000000)⟩, ⟨178, true, (31519/250000)⟩, ⟨69, true, (28101/200000)⟩, ⟨347, true, (303/1600)⟩, ⟨247, true, (166857/1000000)⟩, ⟨268, true, (131977/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 121, [110, 12, 25], ⟨34, true, (486301/1000000)⟩⟩, ⟨.polynomial 42, [111, 108, 24], ⟨38, true, (183687/500000)⟩⟩, ⟨.polynomial 43, [112, 6, 10], ⟨39, true, (72527/200000)⟩⟩, ⟨.polynomial 114, [112, 23, 22], ⟨45, true, (76789/200000)⟩⟩, ⟨.polynomial 45, [113, 6, 25], ⟨49, true, (53709/125000)⟩⟩, ⟨.polynomial 89, [25, 14, 19], ⟨58, true, (132613/250000)⟩⟩, ⟨.polynomial 46, [21, 111, 105], ⟨235, true, (20307/50000)⟩⟩, ⟨.polynomial 47, [35, 110, 15], ⟨239, true, (63611/200000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (63611/200000)⟩, ⟨235, true, (20307/50000)⟩, ⟨58, true, (132613/250000)⟩, ⟨49, true, (53709/125000)⟩, ⟨45, true, (76789/200000)⟩, ⟨39, true, (72527/200000)⟩, ⟨38, true, (183687/500000)⟩, ⟨34, true, (486301/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨239, true, (63611/200000)⟩, ⟨235, true, (20307/50000)⟩, ⟨58, true, (132613/250000)⟩, ⟨49, true, (53709/125000)⟩, ⟨45, true, (76789/200000)⟩, ⟨39, true, (72527/200000)⟩, ⟨38, true, (183687/500000)⟩, ⟨34, true, (486301/1000000)⟩, ⟨379, true, (215601/1000000)⟩, ⟨48, true, (260577/1000000)⟩, ⟨79, true, (238079/1000000)⟩, ⟨178, true, (31519/250000)⟩, ⟨69, true, (28101/200000)⟩, ⟨347, true, (303/1600)⟩, ⟨247, true, (166857/1000000)⟩, ⟨268, true, (131977/1000000)⟩, ⟨369, true, (12913/100000)⟩, ⟨78, true, (233373/1000000)⟩, ⟨345, true, (202333/1000000)⟩, ⟨46, true, (156823/1000000)⟩, ⟨149, true, (11157/100000)⟩, ⟨578, true, (105769/1000000)⟩, ⟨139, true, (7571/50000)⟩, ⟨129, true, (114131/1000000)⟩, ⟨579, true, (140627/1000000)⟩, ⟨457, true, (19927/200000)⟩, ⟨57, true, (19131/100000)⟩, ⟨479, true, (98593/1000000)⟩, ⟨358, true, (182083/1000000)⟩, ⟨126, true, (96243/1000000)⟩, ⟨246, true, (143953/1000000)⟩, ⟨56, true, (243353/1000000)⟩, ⟨356, true, (367741/1000000)⟩, ⟨279, true, (371847/1000000)⟩, ⟨259, true, (458799/1000000)⟩, ⟨14, true, (51577/125000)⟩, ⟨249, true, (11198/15625)⟩, ⟨124, true, (11198/15625)⟩, ⟨35, true, (364241/500000)⟩, ⟨367, true, (181741/1000000)⟩, ⟨478, true, (122617/1000000)⟩, ⟨157, true, (88781/500000)⟩, ⟨37, false, (543919/1000000)⟩, ⟨17, true, (28327/125000)⟩, ⟨678, true, (78859/500000)⟩, ⟨467, true, (58411/500000)⟩, ⟨167, true, (40597/200000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 34, 35, 37, 42, 44, 45, 46, 53, 54, 55, 56, 58, 60, 64, 66, 69, 70, 74, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [14, 78, 25], ⟨245, true, (89873/250000)⟩⟩, ⟨.polynomial 51, [30, 78, 47], ⟨127, true, (98057/250000)⟩⟩, ⟨.polynomial 90, [74, 10, 26], ⟨359, true, (112307/250000)⟩⟩, ⟨.polynomial 108, [28, 48, 69], ⟨456, true, (309457/1000000)⟩⟩, ⟨.polynomial 54, [72, 44, 15], ⟨148, true, (341693/1000000)⟩⟩, ⟨.polynomial 91, [45, 32, 70], ⟨489, true, (31421/100000)⟩⟩, ⟨.polynomial 92, [47, 27, 17], ⟨158, true, (409407/1000000)⟩⟩, ⟨.polynomial 55, [73, 28, 51], ⟨568, true, (356487/1000000)⟩⟩]
def state59 : List Endpoint := [⟨568, true, (356487/1000000)⟩, ⟨158, true, (409407/1000000)⟩, ⟨489, true, (31421/100000)⟩, ⟨148, true, (341693/1000000)⟩, ⟨456, true, (309457/1000000)⟩, ⟨359, true, (112307/250000)⟩, ⟨127, true, (98057/250000)⟩, ⟨245, true, (89873/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [14, 50], ⟨378, true, (43011/250000)⟩⟩, ⟨.polynomial 95, [44, 69], ⟨15, true, (89981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 25, 90, 94, 45, 47, 5], ⟨146, true, (436437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [75, 26, 91, 95, 14, 47, 5], ⟨469, true, (21351/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [76, 27, 92, 96, 55, 10, 23], ⟨167, true, (103757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [77, 28, 93, 97, 23, 46, 78], ⟨679, true, (94779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [76, 46, 45, 97, 77, 18], ⟨46, false, (18583/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [77, 47, 46, 98, 22, 33], ⟨346, true, (238243/1000000)⟩⟩]
def state60 : List Endpoint := [⟨346, true, (238243/1000000)⟩, ⟨46, false, (18583/62500)⟩, ⟨679, true, (94779/500000)⟩, ⟨167, true, (103757/500000)⟩, ⟨469, true, (21351/50000)⟩, ⟨146, true, (436437/1000000)⟩, ⟨15, true, (89981/500000)⟩, ⟨378, true, (43011/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [78, 48, 47, 99, 22, 44], ⟨368, true, (22907/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 49, 48, 100, 26, 91, 87], ⟨468, true, (167281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 50, 49, 101, 99, 40, 85], ⟨169, true, (13767/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [80, 2, 99, 102, 80], ⟨36, false, (201807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 3, 100, 103, 58, 22], ⟨56, true, (244907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 4, 101, 104, 83, 49], ⟨356, false, (471413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [83, 5, 102, 105, 104, 35, 62], ⟨467, true, (117509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [84, 6, 103, 106, 13, 96, 16], ⟨156, true, (306031/1000000)⟩⟩]
def state61 : List Endpoint := [⟨156, true, (306031/1000000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨356, false, (471413/1000000)⟩, ⟨56, true, (244907/1000000)⟩, ⟨36, false, (201807/1000000)⟩, ⟨169, true, (13767/125000)⟩, ⟨468, true, (167281/1000000)⟩, ⟨368, true, (22907/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 49, 50, 106, 104, 6, 16], ⟨678, true, (80059/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [81, 14, 54, 55, 59, 94, 92], ⟨569, true, (278467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [82, 94, 24, 40, 62, 46], ⟨479, true, (6191/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [82, 15, 103, 57, 112, 62, 108], ⟨16, true, (63723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [83, 1, 61, 42, 113, 63, 109], ⟨17, true, (23073/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [82, 3, 105, 108, 30, 29], ⟨236, true, (48627/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [83, 4, 106, 109, 29, 66], ⟨246, true, (144521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 97, 70, 103, 93, 11], ⟨37, false, (271047/500000)⟩⟩]
def state62 : List Endpoint := [⟨37, false, (271047/500000)⟩, ⟨246, true, (144521/1000000)⟩, ⟨236, true, (48627/500000)⟩, ⟨17, true, (23073/100000)⟩, ⟨16, true, (63723/500000)⟩, ⟨479, true, (6191/62500)⟩, ⟨569, true, (278467/1000000)⟩, ⟨678, true, (80059/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨37, false, (271047/500000)⟩, ⟨246, true, (144521/1000000)⟩, ⟨236, true, (48627/500000)⟩, ⟨17, true, (23073/100000)⟩, ⟨16, true, (63723/500000)⟩, ⟨479, true, (6191/62500)⟩, ⟨569, true, (278467/1000000)⟩, ⟨678, true, (80059/500000)⟩, ⟨156, true, (306031/1000000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨356, false, (471413/1000000)⟩, ⟨56, true, (244907/1000000)⟩, ⟨169, true, (13767/125000)⟩, ⟨368, true, (22907/125000)⟩, ⟨346, true, (238243/1000000)⟩, ⟨46, false, (18583/62500)⟩, ⟨679, true, (94779/500000)⟩, ⟨167, true, (103757/500000)⟩, ⟨469, true, (21351/50000)⟩, ⟨146, true, (436437/1000000)⟩, ⟨378, true, (43011/250000)⟩, ⟨568, true, (356487/1000000)⟩, ⟨489, true, (31421/100000)⟩, ⟨456, true, (309457/1000000)⟩, ⟨359, true, (112307/250000)⟩, ⟨235, true, (20307/50000)⟩, ⟨39, true, (72527/200000)⟩, ⟨38, true, (183687/500000)⟩, ⟨379, true, (215601/1000000)⟩, ⟨48, true, (260577/1000000)⟩, ⟨79, true, (238079/1000000)⟩, ⟨178, true, (31519/250000)⟩, ⟨69, true, (28101/200000)⟩, ⟨347, true, (303/1600)⟩, ⟨247, true, (166857/1000000)⟩, ⟨369, true, (12913/100000)⟩, ⟨78, true, (233373/1000000)⟩, ⟨345, true, (202333/1000000)⟩, ⟨46, true, (156823/1000000)⟩, ⟨149, true, (11157/100000)⟩, ⟨139, true, (7571/50000)⟩, ⟨129, true, (114131/1000000)⟩, ⟨358, true, (182083/1000000)⟩, ⟨356, true, (367741/1000000)⟩, ⟨35, true, (364241/500000)⟩, ⟨367, true, (181741/1000000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 33, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 60, 64, 70, 71, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 65, 45, 71, 44, 11], ⟨57, true, (192029/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 66, 46, 72, 28, 57, 80], ⟨78, false, (4557/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [12, 67, 47, 73, 12], ⟨367, false, (285413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [13, 68, 48, 74, 53, 38], ⟨379, false, (98451/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [14, 69, 49, 75, 41, 27], ⟨457, true, (20193/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 70, 50, 76, 77, 13], ⟨157, true, (89229/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [16, 71, 51, 77, 48, 27], ⟨578, true, (13281/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [17, 72, 52, 78, 31, 13], ⟨579, true, (143559/1000000)⟩⟩]
def state63 : List Endpoint := [⟨579, true, (143559/1000000)⟩, ⟨578, true, (13281/125000)⟩, ⟨157, true, (89229/500000)⟩, ⟨457, true, (20193/200000)⟩, ⟨379, false, (98451/250000)⟩, ⟨367, false, (285413/1000000)⟩, ⟨78, false, (4557/12500)⟩, ⟨57, true, (192029/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [18, 73, 53, 79, 48, 74, 20], ⟨179, true, (21581/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [59, 1, 37, 80, 82, 78, 31], ⟨478, true, (61353/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 74, 2, 3, 54, 37, 36], ⟨37, true, (13401/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [59, 75, 3, 4, 22, 90, 43], ⟨67, true, (5183/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 76, 4, 5, 55, 25, 47], ⟨367, true, (4657/25000)⟩⟩, ⟨.polynomial 60, [1, 78], ⟨35, true, (29177/40000)⟩⟩, ⟨.polynomial 61, [90, 23], ⟨124, true, (717359/1000000)⟩⟩, ⟨.polynomial 62, [91, 24], ⟨249, true, (717359/1000000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (717359/1000000)⟩, ⟨124, true, (717359/1000000)⟩, ⟨35, true, (29177/40000)⟩, ⟨367, true, (4657/25000)⟩, ⟨67, true, (5183/40000)⟩, ⟨37, true, (13401/31250)⟩, ⟨478, true, (61353/500000)⟩, ⟨179, true, (21581/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 63, [99, 54, 17], ⟨24, true, (49293/125000)⟩⟩, ⟨.polynomial 96, [100, 5, 93], ⟨27, true, (12623/40000)⟩⟩, ⟨.polynomial 64, [100, 56, 32], ⟨34, true, (244033/500000)⟩⟩, ⟨.polynomial 97, [80, 8, 90], ⟨57, false, (15389/50000)⟩⟩, ⟨.polynomial 65, [102, 24, 90], ⟨13, true, (156723/500000)⟩⟩, ⟨.polynomial 0, [103, 100, 34], ⟨38, true, (46157/125000)⟩⟩, ⟨.polynomial 66, [103, 25, 89], ⟨14, true, (41673/100000)⟩⟩, ⟨.polynomial 98, [22, 59, 16], ⟨58, true, (10633/20000)⟩⟩]
def state65 : List Endpoint := [⟨58, true, (10633/20000)⟩, ⟨14, true, (41673/100000)⟩, ⟨38, true, (46157/125000)⟩, ⟨13, true, (156723/500000)⟩, ⟨57, false, (15389/50000)⟩, ⟨34, true, (244033/500000)⟩, ⟨27, true, (12623/40000)⟩, ⟨24, true, (49293/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 109, [26, 99, 59], ⟨239, true, (39923/125000)⟩⟩, ⟨.polynomial 1, [59, 102, 20], ⟨245, true, (180411/500000)⟩⟩, ⟨.polynomial 2, [104, 101, 32], ⟨259, true, (464467/1000000)⟩⟩, ⟨.polynomial 70, [103, 102, 43], ⟨279, true, (187779/500000)⟩⟩, ⟨.polynomial 115, [61, 56, 33], ⟨349, true, (15751/31250)⟩⟩, ⟨.polynomial 71, [100, 16, 94], ⟨356, true, (9307/25000)⟩⟩, ⟨.polynomial 110, [101, 58, 22], ⟨359, true, (1413/3125)⟩⟩, ⟨.polynomial 99, [26, 40, 96], ⟨456, true, (155737/500000)⟩⟩]
def state66 : List Endpoint := [⟨456, true, (155737/500000)⟩, ⟨359, true, (1413/3125)⟩, ⟨356, true, (9307/25000)⟩, ⟨349, true, (15751/31250)⟩, ⟨279, true, (187779/500000)⟩, ⟨259, true, (464467/1000000)⟩, ⟨245, true, (180411/500000)⟩, ⟨239, true, (39923/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 72, [99, 22, 63], ⟨148, true, (170891/500000)⟩⟩, ⟨.polynomial 116, [23, 38, 97], ⟨489, true, (157381/500000)⟩⟩, ⟨.polynomial 4, [20, 113, 116, 10, 94], ⟨56, true, (245323/1000000)⟩⟩, ⟨.polynomial 111, [60, 110, 10, 113, 87], ⟨236, true, (12179/125000)⟩⟩, ⟨.polynomial 6, [10, 111, 20, 114, 88], ⟨246, true, (18099/125000)⟩⟩, ⟨.polynomial 75, [22, 112, 0, 78, 91], ⟨126, true, (6029/62500)⟩⟩, ⟨.polynomial 117, [19, 8, 120, 75, 99], ⟨346, true, (7553/31250)⟩⟩, ⟨.polynomial 7, [25, 112, 17, 76, 101], ⟨358, true, (37243/200000)⟩⟩]
def state67 : List Endpoint := [⟨358, true, (37243/200000)⟩, ⟨346, true, (7553/31250)⟩, ⟨126, true, (6029/62500)⟩, ⟨246, true, (18099/125000)⟩, ⟨236, true, (12179/125000)⟩, ⟨56, true, (245323/1000000)⟩, ⟨489, true, (157381/500000)⟩, ⟨148, true, (170891/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨358, true, (37243/200000)⟩, ⟨346, true, (7553/31250)⟩, ⟨126, true, (6029/62500)⟩, ⟨246, true, (18099/125000)⟩, ⟨236, true, (12179/125000)⟩, ⟨56, true, (245323/1000000)⟩, ⟨489, true, (157381/500000)⟩, ⟨148, true, (170891/500000)⟩, ⟨456, true, (155737/500000)⟩, ⟨359, true, (1413/3125)⟩, ⟨356, true, (9307/25000)⟩, ⟨349, true, (15751/31250)⟩, ⟨279, true, (187779/500000)⟩, ⟨259, true, (464467/1000000)⟩, ⟨14, true, (41673/100000)⟩, ⟨38, true, (46157/125000)⟩, ⟨13, true, (156723/500000)⟩, ⟨57, false, (15389/50000)⟩, ⟨34, true, (244033/500000)⟩, ⟨27, true, (12623/40000)⟩, ⟨24, true, (49293/125000)⟩, ⟨249, true, (717359/1000000)⟩, ⟨124, true, (717359/1000000)⟩, ⟨35, true, (29177/40000)⟩, ⟨367, true, (4657/25000)⟩, ⟨37, true, (13401/31250)⟩, ⟨478, true, (61353/500000)⟩, ⟨179, true, (21581/200000)⟩, ⟨157, true, (89229/500000)⟩, ⟨379, false, (98451/250000)⟩, ⟨367, false, (285413/1000000)⟩, ⟨78, false, (4557/12500)⟩, ⟨37, false, (271047/500000)⟩, ⟨17, true, (23073/100000)⟩, ⟨16, true, (63723/500000)⟩, ⟨569, true, (278467/1000000)⟩, ⟨678, true, (80059/500000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨356, false, (471413/1000000)⟩, ⟨169, true, (13767/125000)⟩, ⟨46, false, (18583/62500)⟩, ⟨167, true, (103757/500000)⟩, ⟨469, true, (21351/50000)⟩, ⟨146, true, (436437/1000000)⟩, ⟨378, true, (43011/250000)⟩, ⟨235, true, (20307/50000)⟩, ⟨48, true, (260577/1000000)⟩, ⟨79, true, (238079/1000000)⟩, ⟨69, true, (28101/200000)⟩, ⟨247, true, (166857/1000000)⟩, ⟨345, true, (202333/1000000)⟩, ⟨149, true, (11157/100000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 36, 37, 38, 40, 43, 44, 46, 47, 49, 50, 52, 55, 57, 58, 59, 60, 65, 69, 70, 72, 74, 77, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 100, [88, 0, 15, 10, 67], ⟨368, true, (93287/500000)⟩⟩, ⟨.polynomial 77, [50, 52, 22, 74, 62], ⟨479, true, (99131/1000000)⟩⟩, ⟨.polynomial 78, [25, 73, 7, 79, 40], ⟨57, true, (192297/1000000)⟩⟩, ⟨.polynomial 102, [53, 74, 80, 11, 41], ⟨457, true, (101363/1000000)⟩⟩, ⟨.polynomial 112, [81, 39, 13, 75, 42], ⟨579, true, (144137/1000000)⟩⟩, ⟨.polynomial 13, [95, 56, 91, 27, 69], ⟨129, true, (28563/250000)⟩⟩, ⟨.polynomial 14, [22, 78, 92, 84, 69], ⟨139, true, (75761/500000)⟩⟩, ⟨.polynomial 103, [26, 84, 32, 90, 24], ⟨237, true, (56233/250000)⟩⟩]
def state68 : List Endpoint := [⟨237, true, (56233/250000)⟩, ⟨139, true, (75761/500000)⟩, ⟨129, true, (28563/250000)⟩, ⟨579, true, (144137/1000000)⟩, ⟨457, true, (101363/1000000)⟩, ⟨57, true, (192297/1000000)⟩, ⟨479, true, (99131/1000000)⟩, ⟨368, true, (93287/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 122, [33, 78, 55, 52, 39], ⟨379, true, (887/4000)⟩⟩, ⟨.polynomial 104, [86, 45, 53, 80, 39], ⟨578, true, (13529/125000)⟩⟩, ⟨.polynomial 17, [31, 82, 4, 84, 68], ⟨149, true, (111679/1000000)⟩⟩, ⟨.polynomial 20, [91, 96, 18, 99, 90, 45, 66], ⟨46, true, (157119/1000000)⟩⟩, ⟨.polynomial 118, [91, 60, 18, 100, 23, 97, 52], ⟨389, true, (60011/200000)⟩⟩, ⟨.polynomial 82, [88, 38, 13, 100, 92, 10, 44], ⟨345, true, (41191/200000)⟩⟩, ⟨.polynomial 119, [93, 61, 20, 39, 1, 101, 71], ⟨78, true, (4749/20000)⟩⟩, ⟨.polynomial 105, [91, 28, 54, 60, 8, 99, 74], ⟨369, true, (26189/200000)⟩⟩]
def state69 : List Endpoint := [⟨369, true, (26189/200000)⟩, ⟨78, true, (4749/20000)⟩, ⟨345, true, (41191/200000)⟩, ⟨389, true, (60011/200000)⟩, ⟨46, true, (157119/1000000)⟩, ⟨149, true, (111679/1000000)⟩, ⟨578, true, (13529/125000)⟩, ⟨379, true, (887/4000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 106, [60, 105, 1, 20, 31, 98, 48], ⟨268, true, (135541/1000000)⟩⟩, ⟨.polynomial 120, [20, 94, 54, 62, 99, 3, 55], ⟨247, true, (170433/1000000)⟩⟩, ⟨.polynomial 84, [41, 44, 18, 105, 33, 14, 80], ⟨347, true, (95893/500000)⟩⟩, ⟨.polynomial 123, [98, 53, 65, 95, 34, 62, 87], ⟨168, true, (257663/1000000)⟩⟩, ⟨.polynomial 107, [40, 59, 34, 101, 110, 62, 81], ⟨69, true, (70807/500000)⟩⟩, ⟨.polynomial 85, [99, 91, 93, 65, 14, 11, 77], ⟨178, true, (127169/1000000)⟩⟩, ⟨.polynomial 86, [42, 49, 36, 34, 112, 20, 83], ⟨79, true, (241961/1000000)⟩⟩, ⟨.polynomial 87, [41, 93, 102, 0, 38, 21, 52], ⟨48, true, (265353/1000000)⟩⟩]
def state70 : List Endpoint := [⟨48, true, (265353/1000000)⟩, ⟨79, true, (241961/1000000)⟩, ⟨178, true, (127169/1000000)⟩, ⟨69, true, (70807/500000)⟩, ⟨168, true, (257663/1000000)⟩, ⟨347, true, (95893/500000)⟩, ⟨247, true, (170433/1000000)⟩, ⟨268, true, (135541/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨48, true, (265353/1000000)⟩, ⟨79, true, (241961/1000000)⟩, ⟨178, true, (127169/1000000)⟩, ⟨69, true, (70807/500000)⟩, ⟨168, true, (257663/1000000)⟩, ⟨347, true, (95893/500000)⟩, ⟨247, true, (170433/1000000)⟩, ⟨268, true, (135541/1000000)⟩, ⟨369, true, (26189/200000)⟩, ⟨78, true, (4749/20000)⟩, ⟨345, true, (41191/200000)⟩, ⟨46, true, (157119/1000000)⟩, ⟨149, true, (111679/1000000)⟩, ⟨578, true, (13529/125000)⟩, ⟨379, true, (887/4000)⟩, ⟨237, true, (56233/250000)⟩, ⟨139, true, (75761/500000)⟩, ⟨129, true, (28563/250000)⟩, ⟨579, true, (144137/1000000)⟩, ⟨457, true, (101363/1000000)⟩, ⟨57, true, (192297/1000000)⟩, ⟨479, true, (99131/1000000)⟩, ⟨368, true, (93287/500000)⟩, ⟨358, true, (37243/200000)⟩, ⟨346, true, (7553/31250)⟩, ⟨126, true, (6029/62500)⟩, ⟨246, true, (18099/125000)⟩, ⟨236, true, (12179/125000)⟩, ⟨56, true, (245323/1000000)⟩, ⟨356, true, (9307/25000)⟩, ⟨279, true, (187779/500000)⟩, ⟨259, true, (464467/1000000)⟩, ⟨14, true, (41673/100000)⟩, ⟨249, true, (717359/1000000)⟩, ⟨124, true, (717359/1000000)⟩, ⟨35, true, (29177/40000)⟩, ⟨367, true, (4657/25000)⟩, ⟨478, true, (61353/500000)⟩, ⟨157, true, (89229/500000)⟩, ⟨37, false, (271047/500000)⟩, ⟨17, true, (23073/100000)⟩, ⟨678, true, (80059/500000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨167, true, (103757/500000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 36, 37, 38, 45, 46, 47, 48, 50, 52, 56, 57, 60, 61, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 121, [80, 11, 24], ⟨34, true, (98363/200000)⟩⟩, ⟨.polynomial 42, [81, 78, 23], ⟨38, true, (186287/500000)⟩⟩, ⟨.polynomial 43, [82, 5, 10], ⟨39, true, (365559/1000000)⟩⟩, ⟨.polynomial 114, [82, 23, 22], ⟨45, true, (19333/50000)⟩⟩, ⟨.polynomial 45, [83, 5, 25], ⟨49, true, (108523/250000)⟩⟩, ⟨.polynomial 89, [25, 14, 18], ⟨58, true, (537979/1000000)⟩⟩, ⟨.polynomial 46, [21, 81, 75], ⟨235, true, (102733/250000)⟩⟩, ⟨.polynomial 47, [34, 80, 15], ⟨239, true, (321377/1000000)⟩⟩]
def state71 : List Endpoint := [⟨239, true, (321377/1000000)⟩, ⟨235, true, (102733/250000)⟩, ⟨58, true, (537979/1000000)⟩, ⟨49, true, (108523/250000)⟩, ⟨45, true, (19333/50000)⟩, ⟨39, true, (365559/1000000)⟩, ⟨38, true, (186287/500000)⟩, ⟨34, true, (98363/200000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 48, [14, 83, 27], ⟨245, true, (91199/250000)⟩⟩, ⟨.polynomial 51, [34, 83, 52], ⟨127, true, (198489/500000)⟩⟩, ⟨.polynomial 90, [79, 24, 28], ⟨359, true, (458887/1000000)⟩⟩, ⟨.polynomial 108, [30, 53, 74], ⟨456, true, (4873/15625)⟩⟩, ⟨.polynomial 54, [77, 49, 14], ⟨148, true, (2743/8000)⟩⟩, ⟨.polynomial 91, [50, 34, 75], ⟨489, true, (314837/1000000)⟩⟩, ⟨.polynomial 92, [52, 27, 16], ⟨158, true, (413859/1000000)⟩⟩, ⟨.polynomial 55, [78, 28, 56], ⟨568, true, (7227/20000)⟩⟩]
def state72 : List Endpoint := [⟨568, true, (7227/20000)⟩, ⟨158, true, (413859/1000000)⟩, ⟨489, true, (314837/1000000)⟩, ⟨148, true, (2743/8000)⟩, ⟨456, true, (4873/15625)⟩, ⟨359, true, (458887/1000000)⟩, ⟨127, true, (198489/500000)⟩, ⟨245, true, (91199/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 58, [14, 55], ⟨378, true, (21893/125000)⟩⟩, ⟨.polynomial 95, [49, 74], ⟨15, true, (45439/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 25, 95, 99, 50, 52, 5], ⟨146, true, (438913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [80, 26, 96, 100, 14, 52, 5], ⟨469, true, (429641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 27, 97, 101, 60, 10, 22], ⟨167, true, (10549/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 28, 98, 102, 22, 51, 83], ⟨679, true, (48133/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [81, 51, 50, 102, 82, 18], ⟨46, false, (58567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [82, 52, 51, 103, 22, 33], ⟨346, true, (30473/125000)⟩⟩]
def state73 : List Endpoint := [⟨346, true, (30473/125000)⟩, ⟨46, false, (58567/200000)⟩, ⟨679, true, (48133/250000)⟩, ⟨167, true, (10549/50000)⟩, ⟨469, true, (429641/1000000)⟩, ⟨146, true, (438913/1000000)⟩, ⟨15, true, (45439/250000)⟩, ⟨378, true, (21893/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [83, 53, 52, 104, 22, 47], ⟨368, true, (188063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 54, 53, 105, 25, 96, 92], ⟨468, true, (170341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 55, 54, 106, 104, 42, 90], ⟨169, true, (22061/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [85, 2, 104, 107, 85], ⟨36, false, (197/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [86, 3, 105, 108, 63, 22], ⟨56, true, (123277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [87, 4, 106, 109, 88, 52], ⟨356, false, (470609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 5, 107, 110, 109, 35, 67], ⟨467, true, (29499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 6, 108, 111, 13, 101, 16], ⟨156, true, (307993/1000000)⟩⟩]
def state74 : List Endpoint := [⟨156, true, (307993/1000000)⟩, ⟨467, true, (29499/250000)⟩, ⟨356, false, (470609/1000000)⟩, ⟨56, true, (123277/500000)⟩, ⟨36, false, (197/1000)⟩, ⟨169, true, (22061/200000)⟩, ⟨468, true, (170341/1000000)⟩, ⟨368, true, (188063/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [89, 51, 52, 111, 109, 6, 16], ⟨678, true, (162049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [86, 14, 58, 59, 64, 99, 97], ⟨569, true, (28241/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [87, 99, 24, 40, 67, 46], ⟨479, true, (3113/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [87, 15, 108, 61, 117, 67, 113], ⟨16, true, (12789/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [88, 1, 66, 42, 118, 68, 114], ⟨17, true, (46779/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [87, 3, 110, 113, 30, 29], ⟨236, true, (98343/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [88, 4, 111, 114, 29, 71], ⟨246, true, (5813/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 102, 75, 108, 98, 11], ⟨37, false, (540653/1000000)⟩⟩]
def state75 : List Endpoint := [⟨37, false, (540653/1000000)⟩, ⟨246, true, (5813/40000)⟩, ⟨236, true, (98343/1000000)⟩, ⟨17, true, (46779/200000)⟩, ⟨16, true, (12789/100000)⟩, ⟨479, true, (3113/31250)⟩, ⟨569, true, (28241/100000)⟩, ⟨678, true, (162049/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨37, false, (540653/1000000)⟩, ⟨246, true, (5813/40000)⟩, ⟨236, true, (98343/1000000)⟩, ⟨17, true, (46779/200000)⟩, ⟨16, true, (12789/100000)⟩, ⟨479, true, (3113/31250)⟩, ⟨569, true, (28241/100000)⟩, ⟨678, true, (162049/1000000)⟩, ⟨156, true, (307993/1000000)⟩, ⟨467, true, (29499/250000)⟩, ⟨356, false, (470609/1000000)⟩, ⟨56, true, (123277/500000)⟩, ⟨169, true, (22061/200000)⟩, ⟨368, true, (188063/1000000)⟩, ⟨346, true, (30473/125000)⟩, ⟨46, false, (58567/200000)⟩, ⟨679, true, (48133/250000)⟩, ⟨167, true, (10549/50000)⟩, ⟨469, true, (429641/1000000)⟩, ⟨378, true, (21893/125000)⟩, ⟨489, true, (314837/1000000)⟩, ⟨456, true, (4873/15625)⟩, ⟨359, true, (458887/1000000)⟩, ⟨235, true, (102733/250000)⟩, ⟨39, true, (365559/1000000)⟩, ⟨38, true, (186287/500000)⟩, ⟨48, true, (265353/1000000)⟩, ⟨79, true, (241961/1000000)⟩, ⟨178, true, (127169/1000000)⟩, ⟨69, true, (70807/500000)⟩, ⟨168, true, (257663/1000000)⟩, ⟨347, true, (95893/500000)⟩, ⟨247, true, (170433/1000000)⟩, ⟨369, true, (26189/200000)⟩, ⟨78, true, (4749/20000)⟩, ⟨345, true, (41191/200000)⟩, ⟨46, true, (157119/1000000)⟩, ⟨149, true, (111679/1000000)⟩, ⟨578, true, (13529/125000)⟩, ⟨379, true, (887/4000)⟩, ⟨139, true, (75761/500000)⟩, ⟨129, true, (28563/250000)⟩, ⟨356, true, (9307/25000)⟩, ⟨35, true, (29177/40000)⟩, ⟨367, true, (4657/25000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23, 26, 28, 29, 33, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 69, 75, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 64, 44, 70, 43, 11], ⟨57, true, (192869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 65, 45, 71, 26, 56, 79], ⟨78, false, (362871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [12, 66, 46, 72, 12], ⟨367, false, (284609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [13, 67, 47, 73, 52, 36], ⟨379, false, (78587/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [14, 68, 48, 74, 39, 25], ⟨457, true, (102331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 69, 49, 75, 76, 13], ⟨157, true, (179151/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [16, 70, 50, 76, 28, 12], ⟨579, true, (36623/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [17, 71, 51, 77, 47, 72, 19], ⟨179, true, (6749/62500)⟩⟩]
def state76 : List Endpoint := [⟨179, true, (6749/62500)⟩, ⟨579, true, (36623/250000)⟩, ⟨157, true, (179151/1000000)⟩, ⟨457, true, (102331/1000000)⟩, ⟨379, false, (78587/200000)⟩, ⟨367, false, (284609/1000000)⟩, ⟨78, false, (362871/1000000)⟩, ⟨57, true, (192869/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [57, 1, 47, 78, 80, 76, 28], ⟨478, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [56, 72, 2, 47, 52, 34, 33], ⟨37, true, (432067/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [57, 73, 3, 48, 21, 88, 39], ⟨67, true, (32569/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 74, 4, 49, 53, 24, 44], ⟨367, true, (189717/1000000)⟩⟩, ⟨.polynomial 60, [1, 76], ⟨35, true, (365063/500000)⟩⟩, ⟨.polynomial 61, [88, 22], ⟨124, true, (358923/500000)⟩⟩, ⟨.polynomial 62, [89, 23], ⟨249, true, (358923/500000)⟩⟩, ⟨.polynomial 63, [97, 51, 16], ⟨24, true, (98861/250000)⟩⟩]
def state77 : List Endpoint := [⟨24, true, (98861/250000)⟩, ⟨249, true, (358923/500000)⟩, ⟨124, true, (358923/500000)⟩, ⟨35, true, (365063/500000)⟩, ⟨367, true, (189717/1000000)⟩, ⟨67, true, (32569/250000)⟩, ⟨37, true, (432067/1000000)⟩, ⟨478, true, (122791/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 96, [98, 5, 91], ⟨27, true, (79069/250000)⟩⟩, ⟨.polynomial 64, [98, 53, 31], ⟨34, true, (493903/1000000)⟩⟩, ⟨.polynomial 97, [78, 8, 88], ⟨57, false, (60909/200000)⟩⟩, ⟨.polynomial 65, [100, 23, 88], ⟨13, true, (31389/100000)⟩⟩, ⟨.polynomial 0, [101, 98, 33], ⟨38, true, (374063/1000000)⟩⟩, ⟨.polynomial 66, [101, 24, 87], ⟨14, true, (83979/200000)⟩⟩, ⟨.polynomial 98, [21, 56, 60], ⟨58, true, (538551/1000000)⟩⟩, ⟨.polynomial 109, [25, 97, 56], ⟨239, true, (20143/62500)⟩⟩]
def state78 : List Endpoint := [⟨239, true, (20143/62500)⟩, ⟨58, true, (538551/1000000)⟩, ⟨14, true, (83979/200000)⟩, ⟨38, true, (374063/1000000)⟩, ⟨13, true, (31389/100000)⟩, ⟨57, false, (60909/200000)⟩, ⟨34, true, (493903/1000000)⟩, ⟨27, true, (79069/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 1, [56, 100, 19], ⟨245, true, (91441/250000)⟩⟩, ⟨.polynomial 2, [102, 99, 31], ⟨259, true, (46841/100000)⟩⟩, ⟨.polynomial 70, [101, 100, 42], ⟨279, true, (94633/250000)⟩⟩, ⟨.polynomial 115, [58, 66, 32], ⟨349, true, (8018/15625)⟩⟩, ⟨.polynomial 71, [98, 16, 92], ⟨356, true, (375717/1000000)⟩⟩, ⟨.polynomial 110, [99, 68, 22], ⟨359, true, (230621/500000)⟩⟩, ⟨.polynomial 99, [25, 39, 94], ⟨456, true, (313327/1000000)⟩⟩, ⟨.polynomial 72, [97, 22, 59], ⟨148, true, (4287/12500)⟩⟩]
def state79 : List Endpoint := [⟨148, true, (4287/12500)⟩, ⟨456, true, (313327/1000000)⟩, ⟨359, true, (230621/500000)⟩, ⟨356, true, (375717/1000000)⟩, ⟨349, true, (8018/15625)⟩, ⟨279, true, (94633/250000)⟩, ⟨259, true, (46841/100000)⟩, ⟨245, true, (91441/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 116, [23, 37, 95], ⟨489, true, (315407/1000000)⟩⟩, ⟨.polynomial 124, [27, 71, 61], ⟨158, true, (51819/125000)⟩⟩, ⟨.polynomial 4, [21, 112, 115, 11, 93], ⟨56, true, (123401/500000)⟩⟩, ⟨.polynomial 111, [58, 109, 11, 112, 86], ⟨236, true, (49233/500000)⟩⟩, ⟨.polynomial 6, [11, 110, 21, 113, 87], ⟨246, true, (145521/1000000)⟩⟩, ⟨.polynomial 75, [23, 111, 0, 78, 90], ⟨126, true, (96633/1000000)⟩⟩, ⟨.polynomial 117, [20, 9, 119, 73, 98], ⟨346, true, (246767/1000000)⟩⟩, ⟨.polynomial 7, [26, 111, 18, 74, 100], ⟨358, true, (9467/50000)⟩⟩]
def state80 : List Endpoint := [⟨358, true, (9467/50000)⟩, ⟨346, true, (246767/1000000)⟩, ⟨126, true, (96633/1000000)⟩, ⟨246, true, (145521/1000000)⟩, ⟨236, true, (49233/500000)⟩, ⟨56, true, (123401/500000)⟩, ⟨158, true, (51819/125000)⟩, ⟨489, true, (315407/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨358, true, (9467/50000)⟩, ⟨346, true, (246767/1000000)⟩, ⟨126, true, (96633/1000000)⟩, ⟨246, true, (145521/1000000)⟩, ⟨236, true, (49233/500000)⟩, ⟨56, true, (123401/500000)⟩, ⟨158, true, (51819/125000)⟩, ⟨489, true, (315407/1000000)⟩, ⟨148, true, (4287/12500)⟩, ⟨456, true, (313327/1000000)⟩, ⟨359, true, (230621/500000)⟩, ⟨356, true, (375717/1000000)⟩, ⟨349, true, (8018/15625)⟩, ⟨279, true, (94633/250000)⟩, ⟨259, true, (46841/100000)⟩, ⟨14, true, (83979/200000)⟩, ⟨38, true, (374063/1000000)⟩, ⟨13, true, (31389/100000)⟩, ⟨57, false, (60909/200000)⟩, ⟨34, true, (493903/1000000)⟩, ⟨27, true, (79069/250000)⟩, ⟨24, true, (98861/250000)⟩, ⟨249, true, (358923/500000)⟩, ⟨124, true, (358923/500000)⟩, ⟨35, true, (365063/500000)⟩, ⟨367, true, (189717/1000000)⟩, ⟨37, true, (432067/1000000)⟩, ⟨478, true, (122791/1000000)⟩, ⟨179, true, (6749/62500)⟩, ⟨379, false, (78587/200000)⟩, ⟨367, false, (284609/1000000)⟩, ⟨78, false, (362871/1000000)⟩, ⟨37, false, (540653/1000000)⟩, ⟨17, true, (46779/200000)⟩, ⟨16, true, (12789/100000)⟩, ⟨569, true, (28241/100000)⟩, ⟨678, true, (162049/1000000)⟩, ⟨467, true, (29499/250000)⟩, ⟨356, false, (470609/1000000)⟩, ⟨169, true, (22061/200000)⟩, ⟨46, false, (58567/200000)⟩, ⟨167, true, (10549/50000)⟩, ⟨469, true, (429641/1000000)⟩, ⟨378, true, (21893/125000)⟩, ⟨235, true, (102733/250000)⟩, ⟨48, true, (265353/1000000)⟩, ⟨79, true, (241961/1000000)⟩, ⟨69, true, (70807/500000)⟩, ⟨168, true, (257663/1000000)⟩, ⟨247, true, (170433/1000000)⟩, ⟨345, true, (41191/200000)⟩, ⟨149, true, (111679/1000000)⟩, ⟨156, false, (557343/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 36, 37, 38, 40, 43, 44, 46, 47, 49, 50, 52, 55, 57, 58, 59, 63, 66, 67, 69, 70, 72, 75, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 100, [88, 0, 16, 11, 67], ⟨368, true, (190631/1000000)⟩⟩, ⟨.polynomial 77, [50, 52, 23, 74, 62], ⟨479, true, (24917/250000)⟩⟩, ⟨.polynomial 78, [26, 73, 7, 79, 40], ⟨57, true, (6033/31250)⟩⟩, ⟨.polynomial 102, [53, 74, 80, 12, 41], ⟨457, true, (51309/500000)⟩⟩, ⟨.polynomial 112, [81, 39, 14, 75, 42], ⟨579, true, (146957/1000000)⟩⟩, ⟨.polynomial 13, [95, 56, 91, 28, 69], ⟨129, true, (57167/500000)⟩⟩, ⟨.polynomial 14, [23, 78, 92, 84, 69], ⟨139, true, (37899/250000)⟩⟩, ⟨.polynomial 125, [13, 46, 79, 55, 59], ⟨189, true, (125039/1000000)⟩⟩]
def state81 : List Endpoint := [⟨189, true, (125039/1000000)⟩, ⟨139, true, (37899/250000)⟩, ⟨129, true, (57167/500000)⟩, ⟨579, true, (146957/1000000)⟩, ⟨457, true, (51309/500000)⟩, ⟨57, true, (6033/31250)⟩, ⟨479, true, (24917/250000)⟩, ⟨368, true, (190631/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 103, [28, 85, 34, 91, 26], ⟨237, true, (57131/250000)⟩⟩, ⟨.polynomial 122, [35, 79, 55, 52, 40], ⟨379, true, (227519/1000000)⟩⟩, ⟨.polynomial 104, [87, 46, 53, 81, 40], ⟨578, true, (55091/500000)⟩⟩, ⟨.polynomial 17, [33, 83, 5, 85, 69], ⟨149, true, (22351/200000)⟩⟩, ⟨.polynomial 20, [92, 97, 20, 100, 91, 46, 67], ⟨46, true, (1967/12500)⟩⟩, ⟨.polynomial 118, [92, 60, 20, 101, 25, 98, 53], ⟨389, true, (19257/62500)⟩⟩, ⟨.polynomial 82, [89, 40, 14, 101, 93, 11, 45], ⟨345, true, (104369/500000)⟩⟩, ⟨.polynomial 119, [94, 61, 22, 41, 1, 102, 72], ⟨78, true, (240539/1000000)⟩⟩]
def state82 : List Endpoint := [⟨78, true, (240539/1000000)⟩, ⟨345, true, (104369/500000)⟩, ⟨389, true, (19257/62500)⟩, ⟨46, true, (1967/12500)⟩, ⟨149, true, (22351/200000)⟩, ⟨578, true, (55091/500000)⟩, ⟨379, true, (227519/1000000)⟩, ⟨237, true, (57131/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 105, [92, 30, 55, 60, 9, 100, 75], ⟨369, true, (132191/1000000)⟩⟩, ⟨.polynomial 106, [60, 106, 1, 21, 33, 99, 49], ⟨268, true, (138279/1000000)⟩⟩, ⟨.polynomial 120, [21, 95, 55, 62, 100, 3, 56], ⟨247, true, (2163/12500)⟩⟩, ⟨.polynomial 84, [43, 46, 19, 106, 35, 15, 81], ⟨347, true, (193641/1000000)⟩⟩, ⟨.polynomial 107, [41, 59, 35, 101, 110, 62, 81], ⟨69, true, (71229/500000)⟩⟩, ⟨.polynomial 126, [100, 0, 66, 4, 37, 63, 89], ⟨689, true, (17067/62500)⟩⟩, ⟨.polynomial 85, [100, 92, 94, 65, 15, 11, 78], ⟨178, true, (128023/1000000)⟩⟩, ⟨.polynomial 86, [44, 51, 38, 36, 113, 21, 84], ⟨79, true, (9801/40000)⟩⟩]
def state83 : List Endpoint := [⟨79, true, (9801/40000)⟩, ⟨178, true, (128023/1000000)⟩, ⟨689, true, (17067/62500)⟩, ⟨69, true, (71229/500000)⟩, ⟨347, true, (193641/1000000)⟩, ⟨247, true, (2163/12500)⟩, ⟨268, true, (138279/1000000)⟩, ⟨369, true, (132191/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 87, [43, 94, 103, 0, 40, 22, 53], ⟨48, true, (26977/100000)⟩⟩, ⟨.polynomial 121, [113, 12, 26], ⟨34, true, (497127/1000000)⟩⟩, ⟨.polynomial 42, [114, 111, 25], ⟨38, true, (376631/1000000)⟩⟩, ⟨.polynomial 43, [115, 6, 10], ⟨39, true, (367649/1000000)⟩⟩, ⟨.polynomial 114, [115, 25, 24], ⟨45, true, (194337/500000)⟩⟩, ⟨.polynomial 45, [116, 5, 27], ⟨49, true, (437693/1000000)⟩⟩, ⟨.polynomial 89, [27, 14, 19], ⟨58, true, (543777/1000000)⟩⟩, ⟨.polynomial 46, [22, 114, 108], ⟨235, true, (103631/250000)⟩⟩]
def state84 : List Endpoint := [⟨235, true, (103631/250000)⟩, ⟨58, true, (543777/1000000)⟩, ⟨49, true, (437693/1000000)⟩, ⟨45, true, (194337/500000)⟩, ⟨39, true, (367649/1000000)⟩, ⟨38, true, (376631/1000000)⟩, ⟨34, true, (497127/1000000)⟩, ⟨48, true, (26977/100000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨235, true, (103631/250000)⟩, ⟨58, true, (543777/1000000)⟩, ⟨49, true, (437693/1000000)⟩, ⟨45, true, (194337/500000)⟩, ⟨39, true, (367649/1000000)⟩, ⟨38, true, (376631/1000000)⟩, ⟨34, true, (497127/1000000)⟩, ⟨48, true, (26977/100000)⟩, ⟨79, true, (9801/40000)⟩, ⟨178, true, (128023/1000000)⟩, ⟨689, true, (17067/62500)⟩, ⟨69, true, (71229/500000)⟩, ⟨347, true, (193641/1000000)⟩, ⟨247, true, (2163/12500)⟩, ⟨268, true, (138279/1000000)⟩, ⟨369, true, (132191/1000000)⟩, ⟨78, true, (240539/1000000)⟩, ⟨345, true, (104369/500000)⟩, ⟨46, true, (1967/12500)⟩, ⟨149, true, (22351/200000)⟩, ⟨578, true, (55091/500000)⟩, ⟨379, true, (227519/1000000)⟩, ⟨189, true, (125039/1000000)⟩, ⟨139, true, (37899/250000)⟩, ⟨129, true, (57167/500000)⟩, ⟨579, true, (146957/1000000)⟩, ⟨457, true, (51309/500000)⟩, ⟨57, true, (6033/31250)⟩, ⟨479, true, (24917/250000)⟩, ⟨358, true, (9467/50000)⟩, ⟨126, true, (96633/1000000)⟩, ⟨246, true, (145521/1000000)⟩, ⟨236, true, (49233/500000)⟩, ⟨56, true, (123401/500000)⟩, ⟨356, true, (375717/1000000)⟩, ⟨279, true, (94633/250000)⟩, ⟨259, true, (46841/100000)⟩, ⟨14, true, (83979/200000)⟩, ⟨249, true, (358923/500000)⟩, ⟨124, true, (358923/500000)⟩, ⟨35, true, (365063/500000)⟩, ⟨367, true, (189717/1000000)⟩, ⟨478, true, (122791/1000000)⟩, ⟨37, false, (540653/1000000)⟩, ⟨17, true, (46779/200000)⟩, ⟨678, true, (162049/1000000)⟩, ⟨467, true, (29499/250000)⟩, ⟨167, true, (10549/50000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 43, 45, 46, 47, 54, 55, 56, 57, 59, 64, 65, 68, 69, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 47, [32, 76, 15], ⟨239, true, (323657/1000000)⟩⟩, ⟨.polynomial 48, [14, 79, 27], ⟨245, true, (184329/500000)⟩⟩, ⟨.polynomial 51, [32, 79, 49], ⟨127, true, (400613/1000000)⟩⟩, ⟨.polynomial 90, [75, 24, 28], ⟨359, true, (116869/250000)⟩⟩, ⟨.polynomial 108, [30, 50, 70], ⟨456, true, (156807/500000)⟩⟩, ⟨.polynomial 54, [73, 47, 14], ⟨148, true, (171907/500000)⟩⟩, ⟨.polynomial 91, [48, 34, 71], ⟨489, true, (315459/1000000)⟩⟩, ⟨.polynomial 55, [73, 27, 52], ⟨568, true, (365231/1000000)⟩⟩]
def state85 : List Endpoint := [⟨568, true, (365231/1000000)⟩, ⟨489, true, (315459/1000000)⟩, ⟨148, true, (171907/500000)⟩, ⟨456, true, (156807/500000)⟩, ⟨359, true, (116869/250000)⟩, ⟨127, true, (400613/1000000)⟩, ⟨245, true, (184329/500000)⟩, ⟨239, true, (323657/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 58, [13, 51], ⟨378, true, (88791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 23, 89, 93, 46, 48, 3], ⟨146, true, (88171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [74, 24, 90, 94, 12, 48, 3], ⟨469, true, (215909/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 25, 91, 95, 55, 8, 20], ⟨167, true, (2671/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 26, 92, 96, 20, 47, 77], ⟨679, true, (38981/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [75, 47, 46, 96, 76, 16], ⟨46, false, (144719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [76, 48, 47, 97, 20, 31], ⟨346, true, (248539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [77, 49, 48, 98, 20, 44], ⟨368, true, (95897/500000)⟩⟩]
def state86 : List Endpoint := [⟨368, true, (95897/500000)⟩, ⟨346, true, (248539/1000000)⟩, ⟨46, false, (144719/500000)⟩, ⟨679, true, (38981/200000)⟩, ⟨167, true, (2671/12500)⟩, ⟨469, true, (215909/500000)⟩, ⟨146, true, (88171/200000)⟩, ⟨378, true, (88791/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 50, 49, 99, 23, 90, 86], ⟨468, true, (2704/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [78, 1, 97, 100, 78], ⟨36, false, (193269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 2, 98, 101, 58, 19], ⟨56, true, (247819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 3, 99, 102, 81, 48], ⟨356, false, (235001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [81, 4, 100, 103, 102, 32, 62], ⟨467, true, (118373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [82, 5, 101, 104, 102, 44, 43], ⟨169, true, (110631/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [82, 48, 49, 104, 102, 5, 14], ⟨678, true, (32737/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [79, 13, 53, 54, 59, 92, 90], ⟨569, true, (285267/1000000)⟩⟩]
def state87 : List Endpoint := [⟨569, true, (285267/1000000)⟩, ⟨678, true, (32737/200000)⟩, ⟨169, true, (110631/1000000)⟩, ⟨467, true, (118373/1000000)⟩, ⟨356, false, (235001/500000)⟩, ⟨56, true, (247819/1000000)⟩, ⟨36, false, (193269/1000000)⟩, ⟨468, true, (2704/15625)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [80, 92, 21, 37, 62, 43], ⟨479, true, (50011/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 14, 101, 56, 110, 62, 106], ⟨16, true, (128231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [81, 1, 61, 39, 111, 63, 107], ⟨17, true, (236399/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [80, 3, 103, 106, 27, 26], ⟨236, true, (24783/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [81, 4, 104, 107, 26, 66], ⟨246, true, (145909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 95, 70, 101, 91, 11], ⟨37, false, (269771/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 96, 71, 102, 70, 11], ⟨57, true, (193507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 97, 72, 103, 36, 88, 111], ⟨78, false, (72313/200000)⟩⟩]
def state88 : List Endpoint := [⟨78, false, (72313/200000)⟩, ⟨57, true, (193507/1000000)⟩, ⟨37, false, (269771/500000)⟩, ⟨246, true, (145909/1000000)⟩, ⟨236, true, (24783/250000)⟩, ⟨17, true, (236399/1000000)⟩, ⟨16, true, (128231/1000000)⟩, ⟨479, true, (50011/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨78, false, (72313/200000)⟩, ⟨57, true, (193507/1000000)⟩, ⟨37, false, (269771/500000)⟩, ⟨246, true, (145909/1000000)⟩, ⟨236, true, (24783/250000)⟩, ⟨17, true, (236399/1000000)⟩, ⟨16, true, (128231/1000000)⟩, ⟨479, true, (50011/500000)⟩, ⟨569, true, (285267/1000000)⟩, ⟨678, true, (32737/200000)⟩, ⟨169, true, (110631/1000000)⟩, ⟨467, true, (118373/1000000)⟩, ⟨356, false, (235001/500000)⟩, ⟨56, true, (247819/1000000)⟩, ⟨368, true, (95897/500000)⟩, ⟨346, true, (248539/1000000)⟩, ⟨46, false, (144719/500000)⟩, ⟨679, true, (38981/200000)⟩, ⟨167, true, (2671/12500)⟩, ⟨469, true, (215909/500000)⟩, ⟨378, true, (88791/500000)⟩, ⟨489, true, (315459/1000000)⟩, ⟨456, true, (156807/500000)⟩, ⟨359, true, (116869/250000)⟩, ⟨235, true, (103631/250000)⟩, ⟨39, true, (367649/1000000)⟩, ⟨38, true, (376631/1000000)⟩, ⟨79, true, (9801/40000)⟩, ⟨178, true, (128023/1000000)⟩, ⟨689, true, (17067/62500)⟩, ⟨69, true, (71229/500000)⟩, ⟨347, true, (193641/1000000)⟩, ⟨247, true, (2163/12500)⟩, ⟨369, true, (132191/1000000)⟩, ⟨78, true, (240539/1000000)⟩, ⟨345, true, (104369/500000)⟩, ⟨46, true, (1967/12500)⟩, ⟨149, true, (22351/200000)⟩, ⟨578, true, (55091/500000)⟩, ⟨379, true, (227519/1000000)⟩, ⟨139, true, (37899/250000)⟩, ⟨129, true, (57167/500000)⟩, ⟨356, true, (375717/1000000)⟩, ⟨35, true, (365063/500000)⟩, ⟨367, true, (189717/1000000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 32, 36, 37, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 66, 72, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [12, 63, 44, 69, 12], ⟨367, false, (142001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [13, 64, 45, 70, 49, 34], ⟨379, false, (392301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [14, 65, 46, 71, 37, 24], ⟨457, true, (51679/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [15, 66, 47, 72, 26, 11], ⟨579, true, (74473/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 67, 48, 73, 44, 68, 14], ⟨179, true, (108083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [53, 1, 44, 74, 76, 72, 26], ⟨478, true, (61437/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [52, 68, 2, 44, 49, 32, 31], ⟨37, true, (217251/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [53, 69, 3, 45, 20, 84, 37], ⟨67, true, (65429/500000)⟩⟩]
def state89 : List Endpoint := [⟨67, true, (65429/500000)⟩, ⟨37, true, (217251/500000)⟩, ⟨478, true, (61437/500000)⟩, ⟨179, true, (108083/1000000)⟩, ⟨579, true, (74473/500000)⟩, ⟨457, true, (51679/500000)⟩, ⟨379, false, (392301/1000000)⟩, ⟨367, false, (142001/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 70, 4, 46, 50, 22, 41], ⟨367, true, (7693/40000)⟩⟩, ⟨.polynomial 60, [1, 72], ⟨35, true, (182677/250000)⟩⟩, ⟨.polynomial 61, [84, 21], ⟨124, true, (718223/1000000)⟩⟩, ⟨.polynomial 62, [85, 22], ⟨249, true, (718223/1000000)⟩⟩, ⟨.polynomial 63, [93, 48, 15], ⟨24, true, (396269/1000000)⟩⟩, ⟨.polynomial 96, [94, 5, 87], ⟨27, true, (158429/500000)⟩⟩, ⟨.polynomial 64, [94, 50, 29], ⟨34, true, (498899/1000000)⟩⟩, ⟨.polynomial 97, [74, 8, 84], ⟨57, false, (30211/100000)⟩⟩]
def state90 : List Endpoint := [⟨57, false, (30211/100000)⟩, ⟨34, true, (498899/1000000)⟩, ⟨27, true, (158429/500000)⟩, ⟨24, true, (396269/1000000)⟩, ⟨249, true, (718223/1000000)⟩, ⟨124, true, (718223/1000000)⟩, ⟨35, true, (182677/250000)⟩, ⟨367, true, (7693/40000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 65, [96, 22, 84], ⟨13, true, (314231/1000000)⟩⟩, ⟨.polynomial 0, [97, 94, 31], ⟨38, true, (188897/500000)⟩⟩, ⟨.polynomial 66, [97, 23, 83], ⟨14, true, (422399/1000000)⟩⟩, ⟨.polynomial 98, [20, 53, 57], ⟨58, true, (136057/250000)⟩⟩, ⟨.polynomial 109, [24, 93, 53], ⟨239, true, (324323/1000000)⟩⟩, ⟨.polynomial 1, [53, 96, 18], ⟨245, true, (184699/500000)⟩⟩, ⟨.polynomial 2, [98, 95, 30], ⟨259, true, (471267/1000000)⟩⟩, ⟨.polynomial 70, [97, 96, 40], ⟨279, true, (76181/200000)⟩⟩]
def state91 : List Endpoint := [⟨279, true, (76181/200000)⟩, ⟨259, true, (471267/1000000)⟩, ⟨245, true, (184699/500000)⟩, ⟨239, true, (324323/1000000)⟩, ⟨58, true, (136057/250000)⟩, ⟨14, true, (422399/1000000)⟩, ⟨38, true, (188897/500000)⟩, ⟨13, true, (314231/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 115, [55, 63, 31], ⟨349, true, (260591/500000)⟩⟩, ⟨.polynomial 71, [94, 16, 88], ⟨356, true, (15133/40000)⟩⟩, ⟨.polynomial 110, [95, 65, 22], ⟨359, true, (93893/200000)⟩⟩, ⟨.polynomial 99, [24, 38, 90], ⟨456, true, (314731/1000000)⟩⟩, ⟨.polynomial 72, [93, 22, 56], ⟨148, true, (343897/1000000)⟩⟩, ⟨.polynomial 116, [23, 36, 91], ⟨489, true, (39487/125000)⟩⟩, ⟨.polynomial 127, [68, 26, 92], ⟨589, true, (5502/15625)⟩⟩, ⟨.polynomial 4, [21, 108, 111, 11, 89], ⟨56, true, (12401/50000)⟩⟩]
def state92 : List Endpoint := [⟨56, true, (12401/50000)⟩, ⟨589, true, (5502/15625)⟩, ⟨489, true, (39487/125000)⟩, ⟨148, true, (343897/1000000)⟩, ⟨456, true, (314731/1000000)⟩, ⟨359, true, (93893/200000)⟩, ⟨356, true, (15133/40000)⟩, ⟨349, true, (260591/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 111, [56, 105, 11, 108, 82], ⟨236, true, (99221/1000000)⟩⟩, ⟨.polynomial 6, [11, 106, 21, 109, 83], ⟨246, true, (146059/1000000)⟩⟩, ⟨.polynomial 75, [23, 107, 0, 75, 86], ⟨126, true, (96759/1000000)⟩⟩, ⟨.polynomial 7, [25, 106, 17, 70, 95], ⟨358, true, (47947/250000)⟩⟩, ⟨.polynomial 100, [116, 0, 18, 10, 95], ⟨368, true, (193783/1000000)⟩⟩, ⟨.polynomial 77, [69, 74, 25, 102, 90], ⟨479, true, (50031/500000)⟩⟩, ⟨.polynomial 78, [28, 101, 6, 107, 50], ⟨57, true, (96831/500000)⟩⟩, ⟨.polynomial 102, [74, 102, 108, 11, 51], ⟨457, true, (103579/1000000)⟩⟩]
def state93 : List Endpoint := [⟨457, true, (103579/1000000)⟩, ⟨57, true, (96831/500000)⟩, ⟨479, true, (50031/500000)⟩, ⟨368, true, (193783/1000000)⟩, ⟨358, true, (47947/250000)⟩, ⟨126, true, (96759/1000000)⟩, ⟨246, true, (146059/1000000)⟩, ⟨236, true, (99221/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨457, true, (103579/1000000)⟩, ⟨57, true, (96831/500000)⟩, ⟨479, true, (50031/500000)⟩, ⟨368, true, (193783/1000000)⟩, ⟨358, true, (47947/250000)⟩, ⟨126, true, (96759/1000000)⟩, ⟨246, true, (146059/1000000)⟩, ⟨236, true, (99221/1000000)⟩, ⟨56, true, (12401/50000)⟩, ⟨589, true, (5502/15625)⟩, ⟨489, true, (39487/125000)⟩, ⟨148, true, (343897/1000000)⟩, ⟨359, true, (93893/200000)⟩, ⟨356, true, (15133/40000)⟩, ⟨349, true, (260591/500000)⟩, ⟨279, true, (76181/200000)⟩, ⟨259, true, (471267/1000000)⟩, ⟨14, true, (422399/1000000)⟩, ⟨38, true, (188897/500000)⟩, ⟨13, true, (314231/1000000)⟩, ⟨57, false, (30211/100000)⟩, ⟨34, true, (498899/1000000)⟩, ⟨27, true, (158429/500000)⟩, ⟨24, true, (396269/1000000)⟩, ⟨249, true, (718223/1000000)⟩, ⟨124, true, (718223/1000000)⟩, ⟨35, true, (182677/250000)⟩, ⟨367, true, (7693/40000)⟩, ⟨37, true, (217251/500000)⟩, ⟨478, true, (61437/500000)⟩, ⟨179, true, (108083/1000000)⟩, ⟨379, false, (392301/1000000)⟩, ⟨367, false, (142001/500000)⟩, ⟨78, false, (72313/200000)⟩, ⟨37, false, (269771/500000)⟩, ⟨16, true, (128231/1000000)⟩, ⟨569, true, (285267/1000000)⟩, ⟨678, true, (32737/200000)⟩, ⟨169, true, (110631/1000000)⟩, ⟨467, true, (118373/1000000)⟩, ⟨356, false, (235001/500000)⟩, ⟨46, false, (144719/500000)⟩, ⟨167, true, (2671/12500)⟩, ⟨469, true, (215909/500000)⟩, ⟨378, true, (88791/500000)⟩, ⟨235, true, (103631/250000)⟩, ⟨79, true, (9801/40000)⟩, ⟨689, true, (17067/62500)⟩, ⟨69, true, (71229/500000)⟩, ⟨149, true, (22351/200000)⟩, ⟨569, false, (126629/250000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨138, false, (39086038727/62500000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨14, false, (134947/200000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (146829666271/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 38, 39, 40, 42, 46, 48, 49, 50, 51, 52, 56, 58, 59, 60, 64, 67, 69, 70, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 112, [74, 36, 12, 68, 40], ⟨579, true, (149339/1000000)⟩⟩, ⟨.polynomial 13, [88, 50, 84, 26, 62], ⟨129, true, (114397/1000000)⟩⟩, ⟨.polynomial 14, [21, 71, 85, 77, 62], ⟨139, true, (37913/250000)⟩⟩, ⟨.polynomial 103, [25, 77, 31, 83, 23], ⟨237, true, (115647/500000)⟩⟩, ⟨.polynomial 122, [32, 71, 50, 48, 37], ⟨379, true, (29013/125000)⟩⟩, ⟨.polynomial 104, [79, 42, 49, 73, 37], ⟨578, true, (13969/125000)⟩⟩, ⟨.polynomial 17, [30, 75, 4, 77, 61], ⟨149, true, (55907/500000)⟩⟩, ⟨.polynomial 128, [76, 54, 16, 45, 57], ⟨189, true, (15881/125000)⟩⟩]
def state94 : List Endpoint := [⟨189, true, (15881/125000)⟩, ⟨149, true, (55907/500000)⟩, ⟨578, true, (13969/125000)⟩, ⟨379, true, (29013/125000)⟩, ⟨237, true, (115647/500000)⟩, ⟨139, true, (37913/250000)⟩, ⟨129, true, (114397/1000000)⟩, ⟨579, true, (149339/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 20, [85, 90, 19, 93, 84, 43, 60], ⟨46, true, (3151/20000)⟩⟩, ⟨.polynomial 118, [85, 57, 19, 94, 23, 91, 50], ⟨389, true, (314737/1000000)⟩⟩, ⟨.polynomial 82, [82, 38, 14, 94, 86, 11, 43], ⟨345, true, (26363/125000)⟩⟩, ⟨.polynomial 119, [87, 57, 21, 39, 1, 95, 65], ⟨78, true, (121477/500000)⟩⟩, ⟨.polynomial 105, [85, 28, 50, 57, 9, 93, 68], ⟨369, true, (133221/1000000)⟩⟩, ⟨.polynomial 106, [57, 99, 1, 20, 31, 92, 47], ⟨268, true, (17551/125000)⟩⟩, ⟨.polynomial 120, [20, 88, 53, 59, 93, 3, 54], ⟨247, true, (175033/1000000)⟩⟩, ⟨.polynomial 84, [41, 44, 19, 99, 33, 15, 74], ⟨347, true, (195111/1000000)⟩⟩]
def state95 : List Endpoint := [⟨347, true, (195111/1000000)⟩, ⟨247, true, (175033/1000000)⟩, ⟨268, true, (17551/125000)⟩, ⟨369, true, (133221/1000000)⟩, ⟨78, true, (121477/500000)⟩, ⟨345, true, (26363/125000)⟩, ⟨389, true, (314737/1000000)⟩, ⟨46, true, (3151/20000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 107, [39, 54, 33, 94, 103, 59, 74], ⟨69, true, (7161/50000)⟩⟩, ⟨.polynomial 85, [92, 84, 86, 61, 14, 11, 70], ⟨178, true, (128703/1000000)⟩⟩, ⟨.polynomial 86, [41, 48, 35, 33, 105, 20, 76], ⟨79, true, (123741/500000)⟩⟩, ⟨.polynomial 87, [40, 86, 95, 0, 37, 21, 50], ⟨48, true, (273301/1000000)⟩⟩, ⟨.polynomial 42, [105, 102, 23], ⟨38, true, (379783/1000000)⟩⟩, ⟨.polynomial 43, [106, 4, 8], ⟨39, true, (369441/1000000)⟩⟩, ⟨.polynomial 114, [106, 23, 22], ⟨45, true, (390241/1000000)⟩⟩, ⟨.polynomial 45, [107, 4, 25], ⟨49, true, (13767/31250)⟩⟩]
def state96 : List Endpoint := [⟨49, true, (13767/31250)⟩, ⟨45, true, (390241/1000000)⟩, ⟨39, true, (369441/1000000)⟩, ⟨38, true, (379783/1000000)⟩, ⟨48, true, (273301/1000000)⟩, ⟨79, true, (123741/500000)⟩, ⟨178, true, (128703/1000000)⟩, ⟨69, true, (7161/50000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨49, true, (13767/31250)⟩, ⟨45, true, (390241/1000000)⟩, ⟨39, true, (369441/1000000)⟩, ⟨38, true, (379783/1000000)⟩, ⟨48, true, (273301/1000000)⟩, ⟨79, true, (123741/500000)⟩, ⟨178, true, (128703/1000000)⟩, ⟨69, true, (7161/50000)⟩, ⟨347, true, (195111/1000000)⟩, ⟨247, true, (175033/1000000)⟩, ⟨268, true, (17551/125000)⟩, ⟨369, true, (133221/1000000)⟩, ⟨78, true, (121477/500000)⟩, ⟨345, true, (26363/125000)⟩, ⟨46, true, (3151/20000)⟩, ⟨189, true, (15881/125000)⟩, ⟨149, true, (55907/500000)⟩, ⟨578, true, (13969/125000)⟩, ⟨379, true, (29013/125000)⟩, ⟨237, true, (115647/500000)⟩, ⟨139, true, (37913/250000)⟩, ⟨129, true, (114397/1000000)⟩, ⟨579, true, (149339/1000000)⟩, ⟨457, true, (103579/1000000)⟩, ⟨57, true, (96831/500000)⟩, ⟨479, true, (50031/500000)⟩, ⟨358, true, (47947/250000)⟩, ⟨126, true, (96759/1000000)⟩, ⟨246, true, (146059/1000000)⟩, ⟨236, true, (99221/1000000)⟩, ⟨56, true, (12401/50000)⟩, ⟨356, true, (15133/40000)⟩, ⟨279, true, (76181/200000)⟩, ⟨259, true, (471267/1000000)⟩, ⟨14, true, (422399/1000000)⟩, ⟨249, true, (718223/1000000)⟩, ⟨124, true, (718223/1000000)⟩, ⟨35, true, (182677/250000)⟩, ⟨367, true, (7693/40000)⟩, ⟨37, true, (217251/500000)⟩, ⟨478, true, (61437/500000)⟩, ⟨37, false, (269771/500000)⟩, ⟨678, true, (32737/200000)⟩, ⟨467, true, (118373/1000000)⟩, ⟨167, true, (2671/12500)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨45, false, (576819269781/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 37, 39, 40, 41, 48, 49, 50, 51, 52, 53, 58, 61, 63, 66, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 89, [24, 12, 17], ⟨58, true, (34273/62500)⟩⟩, ⟨.polynomial 46, [20, 72, 67], ⟨235, true, (208647/500000)⟩⟩, ⟨.polynomial 47, [31, 71, 13], ⟨239, true, (162721/500000)⟩⟩, ⟨.polynomial 48, [12, 74, 26], ⟨245, true, (92903/250000)⟩⟩, ⟨.polynomial 51, [31, 74, 48], ⟨127, true, (403439/1000000)⟩⟩, ⟨.polynomial 90, [71, 23, 27], ⟨359, true, (474443/1000000)⟩⟩, ⟨.polynomial 108, [29, 49, 66], ⟨456, true, (39369/125000)⟩⟩, ⟨.polynomial 54, [69, 47, 13], ⟨148, true, (344577/1000000)⟩⟩]
def state97 : List Endpoint := [⟨148, true, (344577/1000000)⟩, ⟨456, true, (39369/125000)⟩, ⟨359, true, (474443/1000000)⟩, ⟨127, true, (403439/1000000)⟩, ⟨245, true, (92903/250000)⟩, ⟨239, true, (162721/500000)⟩, ⟨235, true, (208647/500000)⟩, ⟨58, true, (34273/62500)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 91, [48, 33, 67], ⟨489, true, (9873/31250)⟩⟩, ⟨.polynomial 55, [69, 26, 51], ⟨568, true, (368437/1000000)⟩⟩, ⟨.polynomial 58, [13, 51], ⟨378, true, (179481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 21, 84, 88, 45, 47, 3], ⟨146, true, (110603/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [70, 22, 85, 89, 12, 47, 3], ⟨469, true, (433547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [69, 44, 43, 89, 70, 14], ⟨46, false, (35857/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [70, 45, 44, 90, 17, 40], ⟨368, true, (19469/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 46, 45, 91, 19, 83, 79], ⟨468, true, (87611/500000)⟩⟩]
def state98 : List Endpoint := [⟨468, true, (87611/500000)⟩, ⟨368, true, (19469/100000)⟩, ⟨46, false, (35857/125000)⟩, ⟨469, true, (433547/1000000)⟩, ⟨146, true, (110603/250000)⟩, ⟨378, true, (179481/1000000)⟩, ⟨568, true, (368437/1000000)⟩, ⟨489, true, (9873/31250)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [71, 1, 89, 92, 53, 15], ⟨56, true, (9953/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,7, true⟩, [72, 2, 90, 93, 56, 29], ⟨67, true, (131789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [73, 3, 91, 94, 74, 44], ⟨356, false, (18781/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 4, 92, 95, 94, 27, 59], ⟨467, true, (4747/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [75, 5, 93, 96, 94, 40, 35], ⟨169, true, (111033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [75, 44, 45, 96, 94, 5, 11], ⟨678, true, (165013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [73, 10, 49, 50, 55, 85, 83], ⟨569, true, (57483/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 85, 18, 32, 58, 39], ⟨479, true, (100333/1000000)⟩⟩]
def state99 : List Endpoint := [⟨479, true, (100333/1000000)⟩, ⟨569, true, (57483/200000)⟩, ⟨678, true, (165013/1000000)⟩, ⟨169, true, (111033/1000000)⟩, ⟨467, true, (4747/40000)⟩, ⟨356, false, (18781/40000)⟩, ⟨67, true, (131789/1000000)⟩, ⟨56, true, (9953/40000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨479, true, (100333/1000000)⟩, ⟨569, true, (57483/200000)⟩, ⟨678, true, (165013/1000000)⟩, ⟨169, true, (111033/1000000)⟩, ⟨467, true, (4747/40000)⟩, ⟨356, false, (18781/40000)⟩, ⟨67, true, (131789/1000000)⟩, ⟨56, true, (9953/40000)⟩, ⟨368, true, (19469/100000)⟩, ⟨46, false, (35857/125000)⟩, ⟨469, true, (433547/1000000)⟩, ⟨378, true, (179481/1000000)⟩, ⟨489, true, (9873/31250)⟩, ⟨456, true, (39369/125000)⟩, ⟨359, true, (474443/1000000)⟩, ⟨245, true, (92903/250000)⟩, ⟨239, true, (162721/500000)⟩, ⟨235, true, (208647/500000)⟩, ⟨39, true, (369441/1000000)⟩, ⟨38, true, (379783/1000000)⟩, ⟨79, true, (123741/500000)⟩, ⟨69, true, (7161/50000)⟩, ⟨347, true, (195111/1000000)⟩, ⟨247, true, (175033/1000000)⟩, ⟨369, true, (133221/1000000)⟩, ⟨78, true, (121477/500000)⟩, ⟨345, true, (26363/125000)⟩, ⟨46, true, (3151/20000)⟩, ⟨578, true, (13969/125000)⟩, ⟨379, true, (29013/125000)⟩, ⟨129, true, (114397/1000000)⟩, ⟨246, true, (146059/1000000)⟩, ⟨356, true, (15133/40000)⟩, ⟨279, true, (76181/200000)⟩, ⟨14, true, (422399/1000000)⟩, ⟨249, true, (718223/1000000)⟩, ⟨35, true, (182677/250000)⟩, ⟨367, true, (7693/40000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨259, false, (173129/250000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 20, 21, 22, 26, 27, 29, 31, 32, 33, 35, 36, 37, 38, 41, 42, 45, 52, 55, 56, 58, 59, 61, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 10, 61, 31, 70, 34, 66], ⟨16, true, (128501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [44, 1, 34, 24, 71, 35, 67], ⟨17, true, (59601/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,3, false⟩, [43, 3, 63, 66, 19, 18], ⟨236, true, (3117/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 4, 64, 67, 18, 38], ⟨246, true, (146357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 56, 41, 62, 40, 11], ⟨57, true, (97009/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 57, 42, 63, 24, 50, 70], ⟨78, false, (11267/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [11, 58, 43, 64, 11], ⟨367, false, (11341/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [12, 59, 44, 65, 46, 31], ⟨379, false, (24487/62500)⟩⟩]
def state100 : List Endpoint := [⟨379, false, (24487/62500)⟩, ⟨367, false, (11341/40000)⟩, ⟨78, false, (11267/31250)⟩, ⟨57, true, (97009/500000)⟩, ⟨246, true, (146357/1000000)⟩, ⟨236, true, (3117/31250)⟩, ⟨17, true, (59601/250000)⟩, ⟨16, true, (128501/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [13, 60, 45, 66, 34, 21], ⟨457, true, (104157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [14, 61, 46, 67, 23, 10], ⟨579, true, (150903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [49, 0, 39, 68, 70, 66, 22], ⟨478, true, (61469/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [49, 62, 1, 39, 47, 30, 29], ⟨37, true, (87301/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 63, 2, 40, 44, 20, 36], ⟨367, true, (97197/500000)⟩⟩, ⟨.polynomial 60, [19, 65], ⟨35, true, (731639/1000000)⟩⟩, ⟨.polynomial 61, [76, 18], ⟨124, true, (28741/40000)⟩⟩, ⟨.polynomial 62, [77, 19], ⟨249, true, (28741/40000)⟩⟩]
def state101 : List Endpoint := [⟨249, true, (28741/40000)⟩, ⟨124, true, (28741/40000)⟩, ⟨35, true, (731639/1000000)⟩, ⟨367, true, (97197/500000)⟩, ⟨37, true, (87301/200000)⟩, ⟨478, true, (61469/500000)⟩, ⟨579, true, (150903/1000000)⟩, ⟨457, true, (104157/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 63, [85, 43, 12], ⟨24, true, (396907/1000000)⟩⟩, ⟨.polynomial 65, [85, 16, 74], ⟨13, true, (314501/1000000)⟩⟩, ⟨.polynomial 0, [86, 83, 26], ⟨38, true, (38069/100000)⟩⟩, ⟨.polynomial 66, [86, 17, 73], ⟨14, true, (106101/250000)⟩⟩, ⟨.polynomial 98, [15, 45, 48], ⟨58, true, (137181/250000)⟩⟩, ⟨.polynomial 109, [18, 82, 45], ⟨239, true, (65193/200000)⟩⟩, ⟨.polynomial 1, [45, 85, 13], ⟨245, true, (37219/100000)⟩⟩, ⟨.polynomial 2, [87, 84, 24], ⟨259, true, (94683/200000)⟩⟩]
def state102 : List Endpoint := [⟨259, true, (94683/200000)⟩, ⟨245, true, (37219/100000)⟩, ⟨239, true, (65193/200000)⟩, ⟨58, true, (137181/250000)⟩, ⟨14, true, (106101/250000)⟩, ⟨38, true, (38069/100000)⟩, ⟨13, true, (314501/1000000)⟩, ⟨24, true, (396907/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 115, [46, 53, 24], ⟨349, true, (131887/250000)⟩⟩, ⟨.polynomial 71, [83, 12, 77], ⟨356, true, (190197/500000)⟩⟩, ⟨.polynomial 110, [84, 55, 16], ⟨359, true, (476007/1000000)⟩⟩, ⟨.polynomial 99, [18, 31, 79], ⟨456, true, (39479/125000)⟩⟩, ⟨.polynomial 116, [17, 28, 79], ⟨489, true, (316271/1000000)⟩⟩, ⟨.polynomial 4, [15, 94, 97, 8, 76], ⟨56, true, (9963/40000)⟩⟩, ⟨.polynomial 111, [47, 91, 8, 94, 71], ⟨236, true, (49907/500000)⟩⟩, ⟨.polynomial 6, [8, 92, 15, 95, 72], ⟨246, true, (5859/40000)⟩⟩]
def state103 : List Endpoint := [⟨246, true, (5859/40000)⟩, ⟨236, true, (49907/500000)⟩, ⟨56, true, (9963/40000)⟩, ⟨489, true, (316271/1000000)⟩, ⟨456, true, (39479/125000)⟩, ⟨359, true, (476007/1000000)⟩, ⟨356, true, (190197/500000)⟩, ⟨349, true, (131887/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨246, true, (5859/40000)⟩, ⟨236, true, (49907/500000)⟩, ⟨56, true, (9963/40000)⟩, ⟨489, true, (316271/1000000)⟩, ⟨456, true, (39479/125000)⟩, ⟨359, true, (476007/1000000)⟩, ⟨356, true, (190197/500000)⟩, ⟨349, true, (131887/250000)⟩, ⟨259, true, (94683/200000)⟩, ⟨14, true, (106101/250000)⟩, ⟨38, true, (38069/100000)⟩, ⟨13, true, (314501/1000000)⟩, ⟨24, true, (396907/1000000)⟩, ⟨124, true, (28741/40000)⟩, ⟨35, true, (731639/1000000)⟩, ⟨367, true, (97197/500000)⟩, ⟨37, true, (87301/200000)⟩, ⟨478, true, (61469/500000)⟩, ⟨379, false, (24487/62500)⟩, ⟨367, false, (11341/40000)⟩, ⟨78, false, (11267/31250)⟩, ⟨569, true, (57483/200000)⟩, ⟨678, true, (165013/1000000)⟩, ⟨169, true, (111033/1000000)⟩, ⟨467, true, (4747/40000)⟩, ⟨356, false, (18781/40000)⟩, ⟨46, false, (35857/125000)⟩, ⟨469, true, (433547/1000000)⟩, ⟨378, true, (179481/1000000)⟩, ⟨235, true, (208647/500000)⟩, ⟨79, true, (123741/500000)⟩, ⟨69, true, (7161/50000)⟩, ⟨345, true, (26363/125000)⟩, ⟨129, true, (114397/1000000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨349, false, (1558444387/2000000000)⟩, ⟨125, false, (779082469867/1000000000000)⟩, ⟨249, false, (107863/125000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨15, false, (27988412641/50000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 33, 34, 35, 36, 37, 41, 42, 43, 49, 52, 53, 58, 62, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 75, [13, 56, 0, 33, 38], ⟨126, true, (96857/1000000)⟩⟩, ⟨.polynomial 7, [15, 56, 11, 33, 45], ⟨358, true, (24221/125000)⟩⟩, ⟨.polynomial 100, [65, 0, 12, 8, 45], ⟨368, true, (7851/40000)⟩⟩, ⟨.polynomial 78, [17, 50, 5, 56, 28], ⟨57, true, (48563/250000)⟩⟩, ⟨.polynomial 102, [36, 51, 57, 8, 29], ⟨457, true, (104331/1000000)⟩⟩, ⟨.polynomial 112, [58, 26, 10, 52, 30], ⟨579, true, (37803/250000)⟩⟩, ⟨.polynomial 14, [17, 54, 67, 60, 47], ⟨139, true, (151697/1000000)⟩⟩, ⟨.polynomial 122, [23, 53, 37, 35, 27], ⟨379, true, (235791/1000000)⟩⟩]
def state104 : List Endpoint := [⟨379, true, (235791/1000000)⟩, ⟨139, true, (151697/1000000)⟩, ⟨579, true, (37803/250000)⟩, ⟨457, true, (104331/1000000)⟩, ⟨57, true, (48563/250000)⟩, ⟨368, true, (7851/40000)⟩, ⟨358, true, (24221/125000)⟩, ⟨126, true, (96857/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 104, [61, 30, 36, 55, 27], ⟨578, true, (56499/500000)⟩⟩, ⟨.polynomial 118, [64, 40, 12, 72, 16, 69, 35], ⟨389, true, (160001/500000)⟩⟩, ⟨.polynomial 82, [61, 26, 8, 72, 65, 6, 30], ⟨345, true, (5317/25000)⟩⟩, ⟨.polynomial 119, [66, 41, 14, 27, 1, 73, 47], ⟨78, true, (244897/1000000)⟩⟩, ⟨.polynomial 105, [64, 20, 35, 41, 5, 71, 49], ⟨369, true, (33523/250000)⟩⟩, ⟨.polynomial 129, [41, 69, 59, 14, 3, 70, 31], ⟨268, true, (28451/200000)⟩⟩, ⟨.polynomial 84, [28, 31, 12, 76, 24, 9, 54], ⟨347, true, (3927/20000)⟩⟩, ⟨.polynomial 107, [27, 38, 24, 71, 80, 42, 54], ⟨69, true, (14389/100000)⟩⟩]
def state105 : List Endpoint := [⟨69, true, (14389/100000)⟩, ⟨347, true, (3927/20000)⟩, ⟨268, true, (28451/200000)⟩, ⟨369, true, (33523/250000)⟩, ⟨78, true, (244897/1000000)⟩, ⟨345, true, (5317/25000)⟩, ⟨389, true, (160001/500000)⟩, ⟨578, true, (56499/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨69, true, (14389/100000)⟩, ⟨347, true, (3927/20000)⟩, ⟨268, true, (28451/200000)⟩, ⟨369, true, (33523/250000)⟩, ⟨78, true, (244897/1000000)⟩, ⟨345, true, (5317/25000)⟩, ⟨578, true, (56499/500000)⟩, ⟨379, true, (235791/1000000)⟩, ⟨139, true, (151697/1000000)⟩, ⟨579, true, (37803/250000)⟩, ⟨457, true, (104331/1000000)⟩, ⟨57, true, (48563/250000)⟩, ⟨368, true, (7851/40000)⟩, ⟨358, true, (24221/125000)⟩, ⟨126, true, (96857/1000000)⟩, ⟨246, true, (5859/40000)⟩, ⟨56, true, (9963/40000)⟩, ⟨356, true, (190197/500000)⟩, ⟨259, true, (94683/200000)⟩, ⟨14, true, (106101/250000)⟩, ⟨124, true, (28741/40000)⟩, ⟨35, true, (731639/1000000)⟩, ⟨367, true, (97197/500000)⟩, ⟨37, true, (87301/200000)⟩, ⟨478, true, (61469/500000)⟩, ⟨467, true, (4747/40000)⟩, ⟨378, true, (179481/1000000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨359, false, (173129/250000)⟩, ⟨124, false, (107598266601/125000000000)⟩, ⟨58, false, (752148817503/1000000000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨28, false, (116716637183/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2394277757/4000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 25, 29, 30, 31, 32, 33, 40, 44, 50, 51, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 74, 75, 76, 78, 79, 80] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 85, [42, 35, 37, 26, 8, 6, 28], ⟨178, true, (129239/1000000)⟩⟩, ⟨.polynomial 42, [49, 47, 13], ⟨38, true, (15291/40000)⟩⟩, ⟨.polynomial 43, [50, 2, 5], ⟨39, true, (185491/500000)⟩⟩, ⟨.polynomial 89, [14, 7, 9], ⟨58, true, (552147/1000000)⟩⟩, ⟨.polynomial 90, [45, 11, 13], ⟨359, true, (480003/1000000)⟩⟩, ⟨.polynomial 108, [15, 30, 41], ⟨456, true, (158003/500000)⟩⟩, ⟨.polynomial 54, [44, 30, 5], ⟨148, true, (345177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [41, 9, 53, 56, 26, 27, 0], ⟨146, true, (55461/125000)⟩⟩]
def state106 : List Endpoint := [⟨146, true, (55461/125000)⟩, ⟨148, true, (345177/1000000)⟩, ⟨456, true, (158003/500000)⟩, ⟨359, true, (480003/1000000)⟩, ⟨58, true, (552147/1000000)⟩, ⟨39, true, (185491/500000)⟩, ⟨38, true, (15291/40000)⟩, ⟨178, true, (129239/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [40, 25, 24, 56, 6, 21], ⟨368, true, (98501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [40, 0, 55, 57, 30, 5], ⟨56, true, (249741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,7, true⟩, [41, 1, 56, 58, 33, 14], ⟨67, true, (33139/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [42, 2, 57, 59, 43, 24], ⟨356, false, (23457/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [43, 3, 58, 60, 59, 13, 36], ⟨467, true, (118929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [42, 5, 27, 28, 31, 52, 50], ⟨569, true, (289083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 50, 36, 55, 35, 4], ⟨57, true, (194543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 51, 37, 56, 13, 45, 61], ⟨78, false, (359729/1000000)⟩⟩]
def state107 : List Endpoint := [⟨78, false, (359729/1000000)⟩, ⟨57, true, (194543/1000000)⟩, ⟨569, true, (289083/1000000)⟩, ⟨467, true, (118929/1000000)⟩, ⟨356, false, (23457/50000)⟩, ⟨67, true, (33139/250000)⟩, ⟨56, true, (249741/1000000)⟩, ⟨368, true, (98501/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨78, false, (359729/1000000)⟩, ⟨57, true, (194543/1000000)⟩, ⟨569, true, (289083/1000000)⟩, ⟨467, true, (118929/1000000)⟩, ⟨356, false, (23457/50000)⟩, ⟨67, true, (33139/250000)⟩, ⟨368, true, (98501/500000)⟩, ⟨456, true, (158003/500000)⟩, ⟨359, true, (480003/1000000)⟩, ⟨39, true, (185491/500000)⟩, ⟨38, true, (15291/40000)⟩, ⟨369, true, (33523/250000)⟩, ⟨78, true, (244897/1000000)⟩, ⟨345, true, (5317/25000)⟩, ⟨578, true, (56499/500000)⟩, ⟨356, true, (190197/500000)⟩, ⟨35, true, (731639/1000000)⟩, ⟨367, true, (97197/500000)⟩, ⟨589, false, (16382855127/31250000000)⟩, ⟨38, false, (29878893611/62500000000)⟩, ⟨35, false, (207403/250000)⟩, ⟨34, false, (191376773287/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 7, 10, 11, 13, 14, 19, 20, 21, 22, 33, 37, 38, 43, 47, 48, 49, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [4, 23, 17, 27, 13, 7], ⟨457, true, (26201/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [5, 24, 18, 28, 9, 3], ⟨579, true, (152459/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [20, 24, 0, 16, 18, 12, 11], ⟨37, true, (87649/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [21, 25, 1, 17, 18, 9, 14], ⟨367, true, (196079/1000000)⟩⟩, ⟨.polynomial 60, [9, 27], ⟨35, true, (366203/500000)⟩⟩, ⟨.polynomial 0, [38, 36, 11], ⟨38, true, (191501/500000)⟩⟩, ⟨.polynomial 98, [7, 18, 20], ⟨58, true, (276219/500000)⟩⟩, ⟨.polynomial 71, [34, 3, 30], ⟨356, true, (382079/1000000)⟩⟩]
def state108 : List Endpoint := [⟨356, true, (382079/1000000)⟩, ⟨58, true, (276219/500000)⟩, ⟨38, true, (191501/500000)⟩, ⟨35, true, (366203/500000)⟩, ⟨367, true, (196079/1000000)⟩, ⟨37, true, (87649/200000)⟩, ⟨579, true, (152459/1000000)⟩, ⟨457, true, (26201/250000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 99, [7, 11, 31], ⟨456, true, (316733/1000000)⟩⟩, ⟨.polynomial 4, [4, 40, 42, 2, 28], ⟨56, true, (249947/1000000)⟩⟩, ⟨.polynomial 7, [5, 38, 4, 23, 31], ⟨358, true, (195387/1000000)⟩⟩, ⟨.polynomial 100, [44, 0, 5, 3, 31], ⟨368, true, (39659/200000)⟩⟩, ⟨.polynomial 78, [7, 35, 2, 39, 16], ⟨57, true, (12171/62500)⟩⟩, ⟨.polynomial 102, [26, 36, 40, 4, 17], ⟨457, true, (26237/250000)⟩⟩, ⟨.polynomial 82, [40, 11, 3, 46, 42, 1, 14], ⟨345, true, (53539/250000)⟩⟩, ⟨.polynomial 42, [48, 46, 3], ⟨38, true, (76859/200000)⟩⟩]
def state109 : List Endpoint := [⟨38, true, (76859/200000)⟩, ⟨345, true, (53539/250000)⟩, ⟨457, true, (26237/250000)⟩, ⟨57, true, (12171/62500)⟩, ⟨368, true, (39659/200000)⟩, ⟨358, true, (195387/1000000)⟩, ⟨56, true, (249947/1000000)⟩, ⟨456, true, (316733/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 108, [2, 19, 39], ⟨456, true, (316877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [37, 9, 7, 50, 1, 6], ⟨368, true, (19889/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [37, 0, 49, 51, 38, 7], ⟨356, false, (18753/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [0, 42, 15, 46, 4, 2], ⟨457, true, (5267/50000)⟩⟩]
def state110 : List Endpoint := [⟨457, true, (5267/50000)⟩, ⟨356, false, (18753/40000)⟩, ⟨368, true, (19889/100000)⟩, ⟨456, true, (316877/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor2 : Polynomial := [(1,[6]), (-1,[1])]
def factor3 : Polynomial := [(-1,[7]), (1,[0])]
namespace CoordinateRelation4
def terms : SignedPoly := [((-2697/5000),[]), (1,[(2,3,5)]), (1,[(2,5,9)]), (1,[(3,6,7)]), (-1,[(9,6,7)])]
end CoordinateRelation4
def factor4 : Polynomial := [(1,[2]), (1,[4, 13]), (-1,[1, 13]), (-1,[12]), (-1,[2, 9]), (1,[2, 7]), (-1,[8, 13]), (1,[6, 13]), (1,[9, 12]), (-1,[7, 12]), ((-2697/5000),[])]
def factor5 : Polynomial := [(1,[2]),(-1,[4])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-76859/200000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((44733/50000),[]), (1,[3, 8])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1]), ((-17137/125000),[])]
def factor19 : Polynomial := [(-1,[9]), ((756433/1000000),[])]
def factor20 : Polynomial := [(1,[0]), ((-47751/250000),[])]
def factor21 : Polynomial := [(-1,[8]), ((369407/500000),[])]
def factor22 : Polynomial := [(-1,[0]), ((453383/1000000),[])]
def factor23 : Polynomial := [(1,[8]), ((-125157/250000),[])]
def factor24 : Polynomial := [(-1,[10]), (1,[])]
def factor25 : Polynomial := [(1,[12]), ((-17137/125000),[])]
def factor26 : Polynomial := [(-1,[2]), ((207403/250000),[])]
def factor27 : Polynomial := [(-1,[3]), ((207403/250000),[])]
def factor28 : Polynomial := [(1,[7]), ((-47751/250000),[])]
def factor29 : Polynomial := [(1,[11]), ((-286711/1000000),[])]
def factor30 : Polynomial := [(-1,[4]), ((207403/250000),[])]
def factor31 : Polynomial := [(1,[3]), ((-581893/1000000),[])]
def factor32 : Polynomial := [(-1,[5]), ((865739/1000000),[])]
def factor33 : Polynomial := [(1,[4]), ((-593971/1000000),[])]
def factor34 : Polynomial := [(-1,[13]), (1,[])]
def factor35 : Polynomial := [(1,[6]), ((-114967/500000),[])]
def factor36 : Polynomial := [(-1,[11]), ((483131/1000000),[])]
def factor37 : Polynomial := [(1,[9]), ((-513517/1000000),[])]
def factor38 : Polynomial := [(-1,[7]), ((37687/100000),[])]
def factor39 : Polynomial := [(1,[2]), ((-628221/1000000),[])]
def factor40 : Polynomial := [(-1,[6]), ((47639/100000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40], [(54,[18, 19]), (26,[20, 21]), (17,[22, 23]), (2,[20, 24]), (34,[20, 25]), (44,[26, 27]), (21,[26, 28]), (38,[26, 19]), (46,[26, 29]), (9,[27, 30]), (44,[31, 24]), (41,[30, 32]), (58,[30, 28]), (30,[30, 19]), (64,[33, 34]), (91,[32, 21]), (75,[32, 25]), (39,[35, 36]), (23,[28, 25]), (53,[37, 24]), (30,[23, 34]), (30,[37, 25]), (53,[24, 34]), (53,[36, 25]), (34,[0]), (56,[1, 38]), (53,[1, 29]), (58,[2, 38]), (23,[2, 34]), (97,[3, 39]), (2,[3, 40]), (56,[3, 21]), (93,[3, 24]), (23,[4]), (10,[5]), (95,[6]), (2,[7]), (100,[8]), (93,[9]), (58,[10]), (54,[11]), (44,[12]), (15,[13]), (9,[14]), (91,[15]), (41,[16]), (53,[17])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t8
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation4.terms (by
      have hSpread := p.quad_spread (i := 1) (j := 2) (k := 5) (l := 6) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 2) (b := 3)
          (c := 5) (d := 9) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 2) (b := 3) (c := 5) (d := 9) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 2) (b := 3) (c := 5) (d := 9) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (3,9,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (3,9,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 9) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [CoordinateRelation4.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (76859/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((76859/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨457, true, (5267/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((5267/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (17137/125000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (756433/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (47751/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (369407/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (453383/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (125157/250000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (17137/125000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (207403/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (207403/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (47751/250000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (286711/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (207403/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (581893/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (865739/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (593971/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (114967/500000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (483131/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (513517/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (37687/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (628221/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (47639/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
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
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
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
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact weighted_false p hbox hs hstate110


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpppmpppm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpppmm
