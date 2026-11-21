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

/-! The scalar contradiction of the AB/EF route Rpppmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpppmp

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (43655921663/100000000000)⟩, ⟨356, false, (1579/2500)⟩, ⟨135, false, (856913/1000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨245, false, (546946479/800000000)⟩, ⟨239, false, (14491/20000)⟩, ⟨123, false, (6315569057/10000000000)⟩, ⟨235, false, (14491/20000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨18, false, (17533/25000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨45, false, (4278679209/6250000000)⟩, ⟨39, false, (195996635477/250000000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55828625853/125000000000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (184963590997/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (313348243557/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (989383201/3125000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (2972807673/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((2972807673/5000000000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (43655921663/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((43655921663/100000000000))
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
    cap_seed hs (3,4,1) true (43165514959/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((43165514959/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (867637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((867637/1000000))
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
    cap_seed hs (0,8,9) true (51543204313/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((51543204313/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (17533/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((17533/25000))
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
    cap_seed hs (0,4,9) true (49716330187/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((49716330187/62500000000))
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
    cap_seed hs (0,2,9) true (126098104643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((126098104643/250000000000))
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
    cap_seed hs (0,2,4) true (135889583727/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((135889583727/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (313348243557/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-313348243557/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,5,6,8,9⟩
def clause : Clause := [[(-1,[256, 289]), (-1,[258, 269]), (1,[259, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [[(-1,[178, 269]), (-1,[789, 126]), (-1,[189, 267]), (1,[179, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (-1,[289, 467]), (1,[249, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (1,[247, 89]), (-1,[47, 289]), (-1,[27, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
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
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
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
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 7 2 3 8 9
def clause : Clause := [[(-1,[238, 179]), (-1,[389, 127]), (1,[289, 137]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (1,[278, 179]), (-1,[279, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(1,[128, 69]), (-1,[189, 26]), (-1,[289, 16]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (-1,[267, 489]), (1,[247, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 8 0 3 1 9
def clause : Clause := [[(-1,[13, 789]), (1,[139, 78]), (-1,[19, 378]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [[(-1,[235, 78]), (-1,[357, 28]), (-1,[257, 38]), (1,[237, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(-1,[136, 289]), (-1,[169, 238]), (1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C97.terms (by
      have h := p.upper_area.2
      norm_num [C97.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C117.terms (by
      have h := p.upper_area.1
      norm_num [C117.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [31, 92, 78], ⟨268, false, (33881/100000)⟩⟩, ⟨.polynomial 1, [89, 79, 87, 83, 27], ⟨56, true, (170597/1000000)⟩⟩, ⟨.polynomial 2, [95, 60, 92, 64, 13], ⟨29, true, (108979/1000000)⟩⟩, ⟨.polynomial 3, [78, 73, 76, 74, 14], ⟨234, true, (108979/1000000)⟩⟩, ⟨.polynomial 4, [76, 64, 73, 71, 16], ⟨246, true, (124889/1000000)⟩⟩, ⟨.polynomial 5, [72, 63, 70, 65, 17], ⟨268, true, (124889/1000000)⟩⟩, ⟨.polynomial 6, [94, 61, 91, 63, 35], ⟨358, true, (64963/500000)⟩⟩, ⟨.polynomial 7, [94, 0, 92, 61, 35], ⟨138, true, (112641/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (112641/500000)⟩, ⟨358, true, (64963/500000)⟩, ⟨268, true, (124889/1000000)⟩, ⟨246, true, (124889/1000000)⟩, ⟨234, true, (108979/1000000)⟩, ⟨29, true, (108979/1000000)⟩, ⟨56, true, (170597/1000000)⟩, ⟨268, false, (33881/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [103, 53, 91, 79, 31], ⟨247, true, (64513/500000)⟩⟩, ⟨.polynomial 9, [5, 53, 80, 64, 18], ⟨248, true, (5499/50000)⟩⟩, ⟨.polynomial 10, [0, 56, 79, 57, 25], ⟨489, true, (109363/1000000)⟩⟩, ⟨.polynomial 11, [99, 51, 9, 64, 18], ⟨57, true, (127307/1000000)⟩⟩, ⟨.polynomial 12, [80, 65, 78, 66, 30], ⟨157, true, (59809/500000)⟩⟩, ⟨.polynomial 13, [100, 57, 97, 5, 22], ⟨18, true, (162971/1000000)⟩⟩, ⟨.polynomial 14, [101, 55, 94, 68, 18], ⟨15, true, (6309/50000)⟩⟩, ⟨.polynomial 15, [102, 51, 95, 7, 35], ⟨139, true, (70433/500000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (70433/500000)⟩, ⟨15, true, (6309/50000)⟩, ⟨18, true, (162971/1000000)⟩, ⟨157, true, (59809/500000)⟩, ⟨57, true, (127307/1000000)⟩, ⟨489, true, (109363/1000000)⟩, ⟨248, true, (5499/50000)⟩, ⟨247, true, (64513/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 60, 2, 71, 21], ⟨48, true, (67389/500000)⟩⟩, ⟨.polynomial 17, [90, 6, 75, 72, 20], ⟨248, true, (110423/1000000)⟩⟩, ⟨.polynomial 18, [15, 54, 98, 76, 37], ⟨129, true, (11513/100000)⟩⟩, ⟨.polynomial 19, [83, 8, 77, 65, 32], ⟨589, true, (21911/200000)⟩⟩, ⟨.polynomial 20, [89, 55, 79, 9, 30], ⟨479, true, (21911/200000)⟩⟩, ⟨.polynomial 21, [57, 117, 79, 108, 2, 106, 46], ⟨128, true, (80261/250000)⟩⟩, ⟨.polynomial 22, [98, 105, 75, 117, 88, 111, 46], ⟨237, true, (118813/1000000)⟩⟩, ⟨.polynomial 23, [14, 103, 2, 116, 82, 107, 36], ⟨17, true, (115289/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (115289/1000000)⟩, ⟨237, true, (118813/1000000)⟩, ⟨128, true, (80261/250000)⟩, ⟨479, true, (21911/200000)⟩, ⟨589, true, (21911/200000)⟩, ⟨129, true, (11513/100000)⟩, ⟨248, true, (110423/1000000)⟩, ⟨48, true, (67389/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 102, 68, 116, 6, 105, 35], ⟨46, true, (60673/500000)⟩⟩, ⟨.polynomial 25, [69, 116, 3, 108, 7, 1, 39], ⟨78, true, (138471/1000000)⟩⟩, ⟨.polynomial 26, [100, 0, 87, 111, 3, 104, 57], ⟨367, true, (95033/1000000)⟩⟩, ⟨.polynomial 27, [94, 104, 87, 109, 91, 105, 58], ⟨569, true, (154409/1000000)⟩⟩, ⟨.polynomial 28, [89, 105, 87, 106, 88, 2, 59], ⟨679, true, (123419/1000000)⟩⟩, ⟨.polynomial 29, [115, 94, 107, 105, 114, 96, 62], ⟨368, true, (56891/500000)⟩⟩, ⟨.polynomial 30, [114, 96, 75, 124, 113, 98, 45], ⟨17, true, (7889/62500)⟩⟩, ⟨.polynomial 31, [68, 91, 66, 94, 67, 92, 30], ⟨179, true, (127637/1000000)⟩⟩]
def state3 : List Endpoint := [⟨179, true, (127637/1000000)⟩, ⟨17, true, (7889/62500)⟩, ⟨368, true, (56891/500000)⟩, ⟨679, true, (123419/1000000)⟩, ⟨569, true, (154409/1000000)⟩, ⟨367, true, (95033/1000000)⟩, ⟨78, true, (138471/1000000)⟩, ⟨46, true, (60673/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨179, true, (127637/1000000)⟩, ⟨17, true, (7889/62500)⟩, ⟨368, true, (56891/500000)⟩, ⟨679, true, (123419/1000000)⟩, ⟨569, true, (154409/1000000)⟩, ⟨367, true, (95033/1000000)⟩, ⟨78, true, (138471/1000000)⟩, ⟨46, true, (60673/500000)⟩, ⟨479, true, (21911/200000)⟩, ⟨589, true, (21911/200000)⟩, ⟨129, true, (11513/100000)⟩, ⟨248, true, (110423/1000000)⟩, ⟨48, true, (67389/500000)⟩, ⟨139, true, (70433/500000)⟩, ⟨15, true, (6309/50000)⟩, ⟨157, true, (59809/500000)⟩, ⟨57, true, (127307/1000000)⟩, ⟨489, true, (109363/1000000)⟩, ⟨358, true, (64963/500000)⟩, ⟨268, true, (124889/1000000)⟩, ⟨246, true, (124889/1000000)⟩, ⟨234, true, (108979/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨358, false, (43655921663/100000000000)⟩, ⟨135, false, (856913/1000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨239, false, (14491/20000)⟩, ⟨123, false, (6315569057/10000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨14, false, (17533/25000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨27, false, (520928056923/1000000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55828625853/125000000000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 28, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 98, 99, 101, 103, 105, 106, 107, 110, 111, 112, 113, 115, 117, 118, 119, 120, 123, 124, 125, 127] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [51, 82, 73, 67, 10, 2, 31], ⟨369, true, (24951/200000)⟩⟩, ⟨.polynomial 33, [93, 58, 19, 89, 90, 64, 39], ⟨347, true, (15857/125000)⟩⟩, ⟨.polynomial 34, [94, 54, 20, 3, 91, 17, 40], ⟨137, true, (7069/50000)⟩⟩, ⟨.polynomial 35, [72, 88, 17, 8, 94, 58, 46], ⟨167, true, (52633/500000)⟩⟩, ⟨.polynomial 36, [15, 7, 21, 79, 77, 62, 37], ⟨678, true, (101817/1000000)⟩⟩, ⟨.polynomial 37, [74, 89, 19, 7, 96, 59, 48], ⟨168, true, (84293/500000)⟩⟩, ⟨.polynomial 38, [102, 56, 94, 79, 99, 23, 43], ⟨247, true, (146723/1000000)⟩⟩, ⟨.polynomial 39, [101, 91, 26], ⟨28, true, (310889/1000000)⟩⟩]
def state4 : List Endpoint := [⟨28, true, (310889/1000000)⟩, ⟨247, true, (146723/1000000)⟩, ⟨168, true, (84293/500000)⟩, ⟨678, true, (101817/1000000)⟩, ⟨167, true, (52633/500000)⟩, ⟨137, true, (7069/50000)⟩, ⟨347, true, (15857/125000)⟩, ⟨369, true, (24951/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [51, 24, 76], ⟨37, false, (318303/500000)⟩⟩, ⟨.polynomial 41, [99, 93, 11], ⟨38, true, (149891/500000)⟩⟩, ⟨.polynomial 42, [98, 11, 70], ⟨14, true, (9757/31250)⟩⟩, ⟨.polynomial 43, [27, 17, 64], ⟨58, true, (179389/500000)⟩⟩, ⟨.polynomial 44, [94, 86, 11], ⟨239, true, (62151/200000)⟩⟩, ⟨.polynomial 45, [6, 90, 76], ⟨245, true, (332723/1000000)⟩⟩, ⟨.polynomial 46, [7, 47, 22], ⟨279, false, (611359/1000000)⟩⟩, ⟨.polynomial 47, [93, 89, 19], ⟨259, true, (340409/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (340409/1000000)⟩, ⟨279, false, (611359/1000000)⟩, ⟨245, true, (332723/1000000)⟩, ⟨239, true, (62151/200000)⟩, ⟨58, true, (179389/500000)⟩, ⟨14, true, (9757/31250)⟩, ⟨38, true, (149891/500000)⟩, ⟨37, false, (318303/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [92, 91, 12], ⟨127, true, (145633/500000)⟩⟩, ⟨.polynomial 49, [92, 91, 20], ⟨279, true, (309419/1000000)⟩⟩, ⟨.polynomial 50, [86, 23, 73], ⟨356, true, (281033/1000000)⟩⟩, ⟨.polynomial 51, [34, 72, 71], ⟨158, true, (152809/500000)⟩⟩, ⟨.polynomial 52, [72, 20, 70], ⟨189, true, (313637/1000000)⟩⟩, ⟨.polynomial 53, [16, 24, 71], ⟨689, true, (79559/250000)⟩⟩, ⟨.polynomial 54, [4, 69], ⟨79, true, (151857/1000000)⟩⟩, ⟨.polynomial 55, [116, 8], ⟨29, true, (22453/200000)⟩⟩]
def state6 : List Endpoint := [⟨29, true, (22453/200000)⟩, ⟨79, true, (151857/1000000)⟩, ⟨689, true, (79559/250000)⟩, ⟨189, true, (313637/1000000)⟩, ⟨158, true, (152809/500000)⟩, ⟨356, true, (281033/1000000)⟩, ⟨279, true, (309419/1000000)⟩, ⟨127, true, (145633/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [14, 15], ⟨378, true, (113229/1000000)⟩⟩, ⟨.polynomial 57, [84, 47], ⟨489, true, (58423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [73, 101, 111, 120, 16, 107, 1], ⟨368, true, (133527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 46, 111, 121, 16, 107, 86], ⟨146, true, (360447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 47, 112, 122, 116, 21, 85], ⟨467, true, (2563/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 48, 113, 123, 30, 12, 81], ⟨167, true, (3401/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 97, 117, 120, 42, 100, 89], ⟨468, true, (16031/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 4, 115, 121, 123, 19], ⟨56, true, (178291/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (178291/1000000)⟩, ⟨468, true, (16031/125000)⟩, ⟨167, true, (3401/25000)⟩, ⟨467, true, (2563/25000)⟩, ⟨146, true, (360447/1000000)⟩, ⟨368, true, (133527/1000000)⟩, ⟨489, true, (58423/500000)⟩, ⟨378, true, (113229/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 2,8, true⟩, [73, 5, 116, 122, 78, 113], ⟨268, false, (41413/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 6, 117, 123, 76, 51], ⟨356, false, (136167/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [75, 7, 118, 124, 48, 103, 14], ⟨156, true, (28797/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [76, 8, 119, 125, 73, 62], ⟨568, false, (608633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [77, 9, 120, 126, 122, 49, 15], ⟨169, true, (138471/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [77, 97, 38, 125, 132, 71], ⟨127, false, (626713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [78, 98, 39, 126, 14, 71, 48], ⟨279, false, (303687/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [78, 47, 16, 127, 31, 50, 112], ⟨278, true, (10313/50000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (10313/50000)⟩, ⟨279, false, (303687/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨169, true, (138471/1000000)⟩, ⟨568, false, (608633/1000000)⟩, ⟨156, true, (28797/125000)⟩, ⟨356, false, (136167/250000)⟩, ⟨268, false, (41413/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨278, true, (10313/50000)⟩, ⟨279, false, (303687/500000)⟩, ⟨127, false, (626713/1000000)⟩, ⟨169, true, (138471/1000000)⟩, ⟨568, false, (608633/1000000)⟩, ⟨156, true, (28797/125000)⟩, ⟨356, false, (136167/250000)⟩, ⟨268, false, (41413/125000)⟩, ⟨56, true, (178291/1000000)⟩, ⟨468, true, (16031/125000)⟩, ⟨167, true, (3401/25000)⟩, ⟨467, true, (2563/25000)⟩, ⟨146, true, (360447/1000000)⟩, ⟨368, true, (133527/1000000)⟩, ⟨489, true, (58423/500000)⟩, ⟨79, true, (151857/1000000)⟩, ⟨689, true, (79559/250000)⟩, ⟨189, true, (313637/1000000)⟩, ⟨356, true, (281033/1000000)⟩, ⟨279, true, (309419/1000000)⟩, ⟨259, true, (340409/1000000)⟩, ⟨245, true, (332723/1000000)⟩, ⟨239, true, (62151/200000)⟩, ⟨14, true, (9757/31250)⟩, ⟨38, true, (149891/500000)⟩, ⟨247, true, (146723/1000000)⟩, ⟨168, true, (84293/500000)⟩, ⟨137, true, (7069/50000)⟩, ⟨347, true, (15857/125000)⟩, ⟨369, true, (24951/200000)⟩, ⟨367, true, (95033/1000000)⟩, ⟨78, true, (138471/1000000)⟩, ⟨46, true, (60673/500000)⟩, ⟨479, true, (21911/200000)⟩, ⟨589, true, (21911/200000)⟩, ⟨129, true, (11513/100000)⟩, ⟨248, true, (110423/1000000)⟩, ⟨157, true, (59809/500000)⟩, ⟨57, true, (127307/1000000)⟩, ⟨246, true, (124889/1000000)⟩, ⟨234, true, (108979/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨135, false, (856913/1000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨239, false, (14491/20000)⟩, ⟨123, false, (6315569057/10000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55828625853/125000000000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 24, 26, 27, 29, 30, 33, 34, 37, 38, 39, 45, 46, 47, 48, 49, 50, 51, 55, 56, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 95, 96, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 126, 128, 130, 131, 132, 134, 135] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [57, 33, 15, 96, 24, 81, 76], ⟨378, true, (17903/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [58, 34, 16, 97, 95, 10, 17], ⟨678, true, (63031/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 70, 33, 40, 97, 72, 19], ⟨179, true, (63869/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [58, 69, 18, 34, 66, 65], ⟨27, false, (462199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 82, 91, 96, 23, 81, 1], ⟨679, true, (2031/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 34, 90, 97, 106, 103, 100], ⟨16, true, (58437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 18, 93, 45, 26, 79, 76], ⟨569, true, (97769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 40, 26, 32, 108, 30, 102], ⟨17, true, (8559/50000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (8559/50000)⟩, ⟨569, true, (97769/500000)⟩, ⟨16, true, (58437/500000)⟩, ⟨679, true, (2031/15625)⟩, ⟨27, false, (462199/1000000)⟩, ⟨179, true, (63869/500000)⟩, ⟨678, true, (63031/500000)⟩, ⟨378, true, (17903/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [58, 1, 93, 97, 29, 98], ⟨246, true, (26357/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [59, 2, 94, 98, 60, 82], ⟨469, false, (79121/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 8,9, true⟩, [60, 3, 95, 99, 58, 44], ⟨689, false, (630843/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [13, 21, 97, 98, 51, 93, 39], ⟨346, true, (20217/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [13, 7, 97, 98, 12, 96], ⟨268, true, (68923/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [61, 79, 32, 13, 103, 27], ⟨479, true, (58029/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 51, 41, 93, 95, 88, 85], ⟨478, true, (56593/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [21, 84, 45, 94, 95, 20], ⟨157, true, (27059/200000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (27059/200000)⟩, ⟨478, true, (56593/500000)⟩, ⟨479, true, (58029/500000)⟩, ⟨268, true, (68923/500000)⟩, ⟨346, true, (20217/125000)⟩, ⟨689, false, (630843/1000000)⟩, ⟨469, false, (79121/125000)⟩, ⟨246, true, (26357/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [6, 11, 2, 27, 52, 3, 100], ⟨278, true, (209971/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 84, 85, 1, 25, 11, 111], ⟨67, true, (106671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 85, 86, 2, 36, 96, 31], ⟨367, true, (123931/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 1,9, true⟩, [23, 17, 87, 88, 89, 22, 36], ⟨179, true, (133661/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [61, 86, 0, 87, 113, 111, 42], ⟨237, true, (78077/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [10, 87, 16, 19, 96, 95, 94], ⟨457, true, (6021/50000)⟩⟩, ⟨.polynomial 58, [106, 85], ⟨89, true, (411769/1000000)⟩⟩, ⟨.polynomial 59, [122, 81], ⟨58, true, (9967/25000)⟩⟩]
def state11 : List Endpoint := [⟨58, true, (9967/25000)⟩, ⟨89, true, (411769/1000000)⟩, ⟨457, true, (6021/50000)⟩, ⟨237, true, (78077/500000)⟩, ⟨179, true, (133661/1000000)⟩, ⟨367, true, (123931/1000000)⟩, ⟨67, true, (106671/1000000)⟩, ⟨278, true, (209971/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨58, true, (9967/25000)⟩, ⟨89, true, (411769/1000000)⟩, ⟨457, true, (6021/50000)⟩, ⟨237, true, (78077/500000)⟩, ⟨179, true, (133661/1000000)⟩, ⟨367, true, (123931/1000000)⟩, ⟨67, true, (106671/1000000)⟩, ⟨278, true, (209971/1000000)⟩, ⟨157, true, (27059/200000)⟩, ⟨478, true, (56593/500000)⟩, ⟨268, true, (68923/500000)⟩, ⟨346, true, (20217/125000)⟩, ⟨469, false, (79121/125000)⟩, ⟨246, true, (26357/200000)⟩, ⟨17, true, (8559/50000)⟩, ⟨569, true, (97769/500000)⟩, ⟨16, true, (58437/500000)⟩, ⟨679, true, (2031/15625)⟩, ⟨27, false, (462199/1000000)⟩, ⟨678, true, (63031/500000)⟩, ⟨378, true, (17903/125000)⟩, ⟨356, false, (136167/250000)⟩, ⟨268, false, (41413/125000)⟩, ⟨468, true, (16031/125000)⟩, ⟨167, true, (3401/25000)⟩, ⟨467, true, (2563/25000)⟩, ⟨368, true, (133527/1000000)⟩, ⟨489, true, (58423/500000)⟩, ⟨239, true, (62151/200000)⟩, ⟨247, true, (146723/1000000)⟩, ⟨168, true, (84293/500000)⟩, ⟨46, true, (60673/500000)⟩, ⟨129, true, (11513/100000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨139, false, (154963033281/250000000000)⟩, ⟨134, false, (43165514959/50000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨259, false, (14491/20000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨123, false, (6315569057/10000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (143087/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 30, 31, 33, 34, 35, 37, 38, 46, 49, 50, 56, 59, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 115, 116, 118, 119, 120, 121, 124, 125] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [6, 59], ⟨35, true, (706521/1000000)⟩⟩, ⟨.polynomial 61, [72, 26], ⟨124, true, (70237/100000)⟩⟩, ⟨.polynomial 62, [73, 27], ⟨249, true, (70237/100000)⟩⟩, ⟨.polynomial 63, [74, 22], ⟨289, true, (90739/125000)⟩⟩, ⟨.polynomial 64, [85, 35, 17], ⟨24, true, (346131/1000000)⟩⟩, ⟨.polynomial 65, [86, 11, 76], ⟨27, true, (292671/1000000)⟩⟩, ⟨.polynomial 0, [87, 83, 16], ⟨28, true, (161923/500000)⟩⟩, ⟨.polynomial 66, [87, 38, 18], ⟨34, true, (188041/500000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (188041/500000)⟩, ⟨28, true, (161923/500000)⟩, ⟨27, true, (292671/1000000)⟩, ⟨24, true, (346131/1000000)⟩, ⟨289, true, (90739/125000)⟩, ⟨249, true, (70237/100000)⟩, ⟨124, true, (70237/100000)⟩, ⟨35, true, (706521/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [88, 24, 73], ⟨13, true, (151437/500000)⟩⟩, ⟨.polynomial 68, [89, 86, 35], ⟨38, true, (319527/1000000)⟩⟩, ⟨.polynomial 69, [89, 24, 71], ⟨14, true, (17859/50000)⟩⟩, ⟨.polynomial 70, [14, 84, 77], ⟨235, true, (171077/500000)⟩⟩, ⟨.polynomial 71, [41, 85, 14], ⟨245, true, (360143/1000000)⟩⟩, ⟨.polynomial 72, [86, 20, 71], ⟨258, true, (395971/1000000)⟩⟩, ⟨.polynomial 73, [88, 84, 29], ⟨259, true, (190769/500000)⟩⟩, ⟨.polynomial 74, [87, 86, 39], ⟨127, true, (8051/25000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (8051/25000)⟩, ⟨259, true, (190769/500000)⟩, ⟨258, true, (395971/1000000)⟩, ⟨245, true, (360143/1000000)⟩, ⟨235, true, (171077/500000)⟩, ⟨14, true, (17859/50000)⟩, ⟨38, true, (319527/1000000)⟩, ⟨13, true, (151437/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [88, 26, 46], ⟨128, true, (49929/125000)⟩⟩, ⟨.polynomial 76, [88, 87, 34], ⟨279, true, (19749/62500)⟩⟩, ⟨.polynomial 77, [57, 25, 74], ⟨279, false, (282333/500000)⟩⟩, ⟨.polynomial 78, [85, 24, 78], ⟨356, true, (309931/1000000)⟩⟩, ⟨.polynomial 79, [40, 84, 76], ⟨389, true, (41153/125000)⟩⟩, ⟨.polynomial 80, [23, 46, 80], ⟨456, true, (15797/50000)⟩⟩, ⟨.polynomial 81, [83, 31, 79], ⟨148, true, (149593/500000)⟩⟩, ⟨.polynomial 82, [80, 27, 79], ⟨189, true, (319661/1000000)⟩⟩]
def state14 : List Endpoint := [⟨189, true, (319661/1000000)⟩, ⟨148, true, (149593/500000)⟩, ⟨456, true, (15797/50000)⟩, ⟨389, true, (41153/125000)⟩, ⟨356, true, (309931/1000000)⟩, ⟨279, false, (282333/500000)⟩, ⟨279, true, (19749/62500)⟩, ⟨128, true, (49929/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [23, 101, 104, 24, 72], ⟨56, true, (187169/1000000)⟩⟩, ⟨.polynomial 2, [107, 21, 18, 57, 65], ⟨29, true, (126207/1000000)⟩⟩, ⟨.polynomial 4, [13, 96, 23, 100, 67], ⟨246, true, (136379/1000000)⟩⟩, ⟨.polynomial 83, [25, 97, 0, 59, 69], ⟨126, true, (46691/500000)⟩⟩, ⟨.polynomial 84, [57, 98, 25, 99, 9], ⟨246, true, (34961/250000)⟩⟩, ⟨.polynomial 85, [100, 25, 99, 36, 10], ⟨268, true, (154139/1000000)⟩⟩, ⟨.polynomial 6, [29, 98, 20, 99, 81], ⟨358, true, (69293/500000)⟩⟩, ⟨.polynomial 86, [23, 8, 20, 99, 69], ⟨48, true, (16881/100000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (16881/100000)⟩, ⟨358, true, (69293/500000)⟩, ⟨268, true, (154139/1000000)⟩, ⟨246, true, (34961/250000)⟩, ⟨126, true, (46691/500000)⟩, ⟨246, true, (136379/1000000)⟩, ⟨29, true, (126207/1000000)⟩, ⟨56, true, (187169/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [31, 91, 7, 98, 53], ⟨57, true, (76297/500000)⟩⟩, ⟨.polynomial 14, [24, 93, 111, 100, 70], ⟨15, true, (64881/500000)⟩⟩, ⟨.polynomial 17, [109, 61, 30, 102, 70], ⟨248, true, (57919/500000)⟩⟩, ⟨.polynomial 18, [9, 11, 113, 31, 80], ⟨129, true, (6539/50000)⟩⟩, ⟨.polynomial 20, [33, 92, 18, 63, 75], ⟨479, true, (117839/1000000)⟩⟩, ⟨.polynomial 24, [35, 114, 14, 118, 2, 53, 77], ⟨46, true, (64241/500000)⟩⟩, ⟨.polynomial 25, [15, 32, 21, 117, 3, 52, 81], ⟨78, true, (166193/1000000)⟩⟩, ⟨.polynomial 27, [113, 40, 109, 39, 24, 116, 92], ⟨569, true, (52807/250000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (52807/250000)⟩, ⟨78, true, (166193/1000000)⟩, ⟨46, true, (64241/500000)⟩, ⟨479, true, (117839/1000000)⟩, ⟨129, true, (6539/50000)⟩, ⟨248, true, (57919/500000)⟩, ⟨15, true, (64881/500000)⟩, ⟨57, true, (76297/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [111, 41, 22, 117, 110, 1, 93], ⟨679, true, (158413/1000000)⟩⟩, ⟨.polynomial 29, [121, 27, 118, 29, 31, 115, 95], ⟨368, true, (71889/500000)⟩⟩, ⟨.polynomial 31, [99, 112, 98, 14, 18, 113, 64], ⟨179, true, (2841/20000)⟩⟩, ⟨.polynomial 32, [19, 119, 39, 108, 7, 1, 83], ⟨369, true, (17469/125000)⟩⟩, ⟨.polynomial 87, [119, 1, 23, 28, 72, 101, 83], ⟨137, true, (42683/250000)⟩⟩, ⟨.polynomial 88, [43, 122, 34, 15, 127, 68, 100], ⟨168, true, (194721/1000000)⟩⟩, ⟨.polynomial 89, [33, 102, 108, 53, 31, 55, 88], ⟨578, true, (55441/500000)⟩⟩, ⟨.polynomial 90, [42, 4, 36, 29, 129, 10, 90], ⟨79, true, (198907/1000000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (198907/1000000)⟩, ⟨578, true, (55441/500000)⟩, ⟨168, true, (194721/1000000)⟩, ⟨137, true, (42683/250000)⟩, ⟨369, true, (17469/125000)⟩, ⟨179, true, (2841/20000)⟩, ⟨368, true, (71889/500000)⟩, ⟨679, true, (158413/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨79, true, (198907/1000000)⟩, ⟨578, true, (55441/500000)⟩, ⟨168, true, (194721/1000000)⟩, ⟨137, true, (42683/250000)⟩, ⟨369, true, (17469/125000)⟩, ⟨179, true, (2841/20000)⟩, ⟨368, true, (71889/500000)⟩, ⟨679, true, (158413/1000000)⟩, ⟨569, true, (52807/250000)⟩, ⟨78, true, (166193/1000000)⟩, ⟨46, true, (64241/500000)⟩, ⟨479, true, (117839/1000000)⟩, ⟨129, true, (6539/50000)⟩, ⟨248, true, (57919/500000)⟩, ⟨15, true, (64881/500000)⟩, ⟨57, true, (76297/500000)⟩, ⟨48, true, (16881/100000)⟩, ⟨358, true, (69293/500000)⟩, ⟨268, true, (154139/1000000)⟩, ⟨246, true, (34961/250000)⟩, ⟨126, true, (46691/500000)⟩, ⟨148, true, (149593/500000)⟩, ⟨456, true, (15797/50000)⟩, ⟨389, true, (41153/125000)⟩, ⟨356, true, (309931/1000000)⟩, ⟨279, false, (282333/500000)⟩, ⟨14, true, (17859/50000)⟩, ⟨13, true, (151437/500000)⟩, ⟨27, true, (292671/1000000)⟩, ⟨24, true, (346131/1000000)⟩, ⟨289, true, (90739/125000)⟩, ⟨249, true, (70237/100000)⟩, ⟨124, true, (70237/100000)⟩, ⟨35, true, (706521/1000000)⟩, ⟨367, true, (123931/1000000)⟩, ⟨67, true, (106671/1000000)⟩, ⟨157, true, (27059/200000)⟩, ⟨478, true, (56593/500000)⟩, ⟨469, false, (79121/125000)⟩, ⟨17, true, (8559/50000)⟩, ⟨16, true, (58437/500000)⟩, ⟨27, false, (462199/1000000)⟩, ⟨678, true, (63031/500000)⟩, ⟨378, true, (17903/125000)⟩, ⟨356, false, (136167/250000)⟩, ⟨167, true, (3401/25000)⟩, ⟨467, true, (2563/25000)⟩, ⟨489, true, (58423/500000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨123, false, (6315569057/10000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨13, false, (15024255629/25000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 37, 39, 42, 43, 44, 45, 46, 47, 53, 54, 56, 57, 60, 62, 64, 66, 67, 68, 69, 72, 73, 75, 81, 82, 83, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [29, 68, 88, 30, 28, 47, 57], ⟨247, true, (4059/25000)⟩⟩, ⟨.polynomial 39, [91, 87, 19], ⟨28, true, (340139/1000000)⟩⟩, ⟨.polynomial 41, [91, 88, 8], ⟨38, true, (164889/500000)⟩⟩, ⟨.polynomial 43, [18, 12, 4], ⟨58, true, (429669/1000000)⟩⟩, ⟨.polynomial 91, [13, 4, 72], ⟨89, true, (4581/10000)⟩⟩, ⟨.polynomial 92, [90, 25, 81], ⟨123, true, (139691/500000)⟩⟩, ⟨.polynomial 44, [91, 86, 10], ⟨239, true, (40719/125000)⟩⟩, ⟨.polynomial 93, [62, 6, 79], ⟨127, false, (614343/1000000)⟩⟩]
def state18 : List Endpoint := [⟨127, false, (614343/1000000)⟩, ⟨239, true, (40719/125000)⟩, ⟨123, true, (139691/500000)⟩, ⟨89, true, (4581/10000)⟩, ⟨58, true, (429669/1000000)⟩, ⟨38, true, (164889/500000)⟩, ⟨28, true, (340139/1000000)⟩, ⟨247, true, (4059/25000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [91, 88, 16], ⟨259, true, (99307/250000)⟩⟩, ⟨.polynomial 48, [29, 90, 54], ⟨127, true, (161211/500000)⟩⟩, ⟨.polynomial 49, [91, 90, 17], ⟨279, true, (344413/1000000)⟩⟩, ⟨.polynomial 94, [0, 63, 79], ⟨278, false, (26889/62500)⟩⟩, ⟨.polynomial 95, [58, 23, 19], ⟨469, true, (94693/250000)⟩⟩, ⟨.polynomial 51, [49, 14, 82], ⟨158, true, (339177/1000000)⟩⟩, ⟨.polynomial 52, [83, 19, 82], ⟨189, true, (6561/20000)⟩⟩, ⟨.polynomial 53, [57, 22, 83], ⟨689, true, (15099/40000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (15099/40000)⟩, ⟨189, true, (6561/20000)⟩, ⟨158, true, (339177/1000000)⟩, ⟨469, true, (94693/250000)⟩, ⟨278, false, (26889/62500)⟩, ⟨279, true, (344413/1000000)⟩, ⟨127, true, (161211/500000)⟩, ⟨259, true, (99307/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 96, [38, 60], ⟨345, true, (73863/500000)⟩⟩, ⟨.polynomial 57, [38, 65], ⟨489, true, (1253/10000)⟩⟩, ⟨.polynomial 97, [1], ⟨135, false, (426137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [60, 100, 54, 109, 16, 103, 62], ⟨368, true, (37687/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 38, 106, 110, 46, 52, 41], ⟨146, true, (193833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 39, 107, 111, 109, 20, 58], ⟨467, true, (27217/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 40, 108, 112, 61, 12, 91], ⟨167, true, (156617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 99, 63, 112, 39, 102, 44], ⟨468, true, (68319/500000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (68319/500000)⟩, ⟨167, true, (156617/1000000)⟩, ⟨467, true, (27217/250000)⟩, ⟨146, true, (193833/500000)⟩, ⟨368, true, (37687/250000)⟩, ⟨135, false, (426137/500000)⟩, ⟨489, true, (1253/10000)⟩, ⟨345, true, (73863/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [84, 4, 110, 113, 57, 20], ⟨56, true, (192417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [85, 5, 111, 114, 87, 42], ⟨356, false, (271601/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [86, 6, 112, 115, 40, 104, 12], ⟨156, true, (59607/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [86, 38, 27, 115, 25, 40, 57], ⟨278, true, (220391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [87, 39, 28, 116, 25, 107, 51], ⟨378, true, (155693/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [88, 40, 29, 117, 115, 5, 13], ⟨678, true, (13717/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [87, 98, 30, 39, 95, 94], ⟨27, false, (461513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 107, 51, 116, 61, 54, 16], ⟨689, true, (38681/100000)⟩⟩]
def state21 : List Endpoint := [⟨689, true, (38681/100000)⟩, ⟨27, false, (461513/1000000)⟩, ⟨678, true, (13717/100000)⟩, ⟨378, true, (155693/1000000)⟩, ⟨278, true, (220391/1000000)⟩, ⟨156, true, (59607/250000)⟩, ⟨356, false, (271601/500000)⟩, ⟨56, true, (192417/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [87, 11, 52, 51, 23, 105, 103], ⟨569, true, (3572/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [87, 20, 113, 52, 124, 59, 120], ⟨16, true, (30329/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [88, 21, 114, 53, 66, 46], ⟨126, true, (24091/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [89, 46, 24, 34, 126, 61, 122], ⟨17, true, (197867/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [28, 13, 117, 1, 49, 57, 73], ⟨468, true, (71009/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [62, 44, 117, 118, 36, 68], ⟨246, true, (7121/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [63, 45, 118, 119, 10, 68], ⟨268, true, (31171/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [91, 7, 119, 0, 91], ⟨689, false, (309391/500000)⟩⟩]
def state22 : List Endpoint := [⟨689, false, (309391/500000)⟩, ⟨268, true, (31171/200000)⟩, ⟨246, true, (7121/50000)⟩, ⟨468, true, (71009/500000)⟩, ⟨17, true, (197867/1000000)⟩, ⟨126, true, (24091/250000)⟩, ⟨16, true, (30329/250000)⟩, ⟨569, true, (3572/15625)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨689, false, (309391/500000)⟩, ⟨268, true, (31171/200000)⟩, ⟨246, true, (7121/50000)⟩, ⟨468, true, (71009/500000)⟩, ⟨17, true, (197867/1000000)⟩, ⟨126, true, (24091/250000)⟩, ⟨16, true, (30329/250000)⟩, ⟨569, true, (3572/15625)⟩, ⟨27, false, (461513/1000000)⟩, ⟨678, true, (13717/100000)⟩, ⟨378, true, (155693/1000000)⟩, ⟨278, true, (220391/1000000)⟩, ⟨156, true, (59607/250000)⟩, ⟨356, false, (271601/500000)⟩, ⟨56, true, (192417/1000000)⟩, ⟨167, true, (156617/1000000)⟩, ⟨467, true, (27217/250000)⟩, ⟨368, true, (37687/250000)⟩, ⟨135, false, (426137/500000)⟩, ⟨489, true, (1253/10000)⟩, ⟨345, true, (73863/500000)⟩, ⟨189, true, (6561/20000)⟩, ⟨278, false, (26889/62500)⟩, ⟨279, true, (344413/1000000)⟩, ⟨239, true, (40719/125000)⟩, ⟨123, true, (139691/500000)⟩, ⟨89, true, (4581/10000)⟩, ⟨38, true, (164889/500000)⟩, ⟨28, true, (340139/1000000)⟩, ⟨247, true, (4059/25000)⟩, ⟨578, true, (55441/500000)⟩, ⟨168, true, (194721/1000000)⟩, ⟨137, true, (42683/250000)⟩, ⟨679, true, (158413/1000000)⟩, ⟨78, true, (166193/1000000)⟩, ⟨46, true, (64241/500000)⟩, ⟨129, true, (6539/50000)⟩, ⟨248, true, (57919/500000)⟩, ⟨148, true, (149593/500000)⟩, ⟨456, true, (15797/50000)⟩, ⟨356, true, (309931/1000000)⟩, ⟨13, true, (151437/500000)⟩, ⟨289, true, (90739/125000)⟩, ⟨249, true, (70237/100000)⟩, ⟨35, true, (706521/1000000)⟩, ⟨367, true, (123931/1000000)⟩, ⟨157, true, (27059/200000)⟩, ⟨469, false, (79121/125000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 28, 29, 33, 34, 35, 37, 38, 39, 41, 42, 43, 47, 49, 50, 52, 53, 61, 62, 64, 67, 70, 71, 73, 74, 76, 78, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [52, 66, 23, 11, 28, 56], ⟨78, false, (372471/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [53, 67, 24, 12, 44, 20], ⟨479, true, (125023/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,9, true⟩, [54, 68, 25, 13, 38, 23], ⟨179, true, (144239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 49, 35, 78, 80, 75, 41], ⟨478, true, (57749/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 72, 49, 79, 48, 18], ⟨57, true, (9619/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [18, 73, 50, 80, 81, 17], ⟨157, true, (137039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [53, 39, 4, 22, 43, 7, 48], ⟨278, true, (3573/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 74, 37, 1, 51, 48, 34], ⟨37, true, (358389/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (358389/1000000)⟩, ⟨278, true, (3573/15625)⟩, ⟨157, true, (137039/1000000)⟩, ⟨57, true, (9619/62500)⟩, ⟨478, true, (57749/500000)⟩, ⟨179, true, (144239/1000000)⟩, ⟨479, true, (125023/1000000)⟩, ⟨78, false, (372471/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 75, 38, 2, 22, 14, 92], ⟨67, true, (54839/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 76, 39, 3, 49, 83, 26], ⟨367, true, (16353/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [58, 76, 7, 77, 35, 92, 34], ⟨237, true, (991/6250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [11, 77, 44, 20, 50, 83, 82], ⟨457, true, (63253/500000)⟩⟩, ⟨.polynomial 60, [3, 80], ⟨35, true, (88691/125000)⟩⟩, ⟨.polynomial 61, [92, 29], ⟨124, true, (354359/500000)⟩⟩, ⟨.polynomial 62, [93, 30], ⟨249, true, (354359/500000)⟩⟩, ⟨.polynomial 63, [94, 24], ⟨289, true, (36851/50000)⟩⟩]
def state24 : List Endpoint := [⟨289, true, (36851/50000)⟩, ⟨249, true, (354359/500000)⟩, ⟨124, true, (354359/500000)⟩, ⟨35, true, (88691/125000)⟩, ⟨457, true, (63253/500000)⟩, ⟨237, true, (991/6250)⟩, ⟨367, true, (16353/125000)⟩, ⟨67, true, (54839/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [104, 51, 18], ⟨24, true, (181951/500000)⟩⟩, ⟨.polynomial 65, [105, 8, 96], ⟨27, true, (147839/500000)⟩⟩, ⟨.polynomial 0, [106, 102, 19], ⟨28, true, (68371/200000)⟩⟩, ⟨.polynomial 67, [106, 25, 93], ⟨13, true, (76829/250000)⟩⟩, ⟨.polynomial 68, [107, 104, 37], ⟨38, true, (84187/250000)⟩⟩, ⟨.polynomial 69, [107, 25, 91], ⟨14, true, (383867/1000000)⟩⟩, ⟨.polynomial 98, [17, 56, 52], ⟨58, true, (430979/1000000)⟩⟩, ⟨.polynomial 70, [12, 103, 98], ⟨235, true, (4307/12500)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (4307/12500)⟩, ⟨58, true, (430979/1000000)⟩, ⟨14, true, (383867/1000000)⟩, ⟨38, true, (84187/250000)⟩, ⟨13, true, (76829/250000)⟩, ⟨28, true, (68371/200000)⟩, ⟨27, true, (147839/500000)⟩, ⟨24, true, (181951/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 71, [53, 104, 12], ⟨245, true, (190933/500000)⟩⟩, ⟨.polynomial 72, [105, 18, 55], ⟨258, true, (216277/500000)⟩⟩, ⟨.polynomial 73, [107, 104, 33], ⟨259, true, (25913/62500)⟩⟩, ⟨.polynomial 74, [32, 106, 42], ⟨127, true, (345981/1000000)⟩⟩, ⟨.polynomial 75, [33, 29, 59], ⟨128, true, (22347/50000)⟩⟩, ⟨.polynomial 77, [81, 22, 95], ⟨279, false, (109193/200000)⟩⟩, ⟨.polynomial 78, [105, 20, 98], ⟨356, true, (39603/125000)⟩⟩, ⟨.polynomial 79, [41, 104, 97], ⟨389, true, (341693/1000000)⟩⟩]
def state26 : List Endpoint := [⟨389, true, (341693/1000000)⟩, ⟨356, true, (39603/125000)⟩, ⟨279, false, (109193/200000)⟩, ⟨128, true, (22347/50000)⟩, ⟨127, true, (345981/1000000)⟩, ⟨259, true, (25913/62500)⟩, ⟨258, true, (216277/500000)⟩, ⟨245, true, (190933/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨389, true, (341693/1000000)⟩, ⟨356, true, (39603/125000)⟩, ⟨279, false, (109193/200000)⟩, ⟨128, true, (22347/50000)⟩, ⟨127, true, (345981/1000000)⟩, ⟨259, true, (25913/62500)⟩, ⟨258, true, (216277/500000)⟩, ⟨245, true, (190933/500000)⟩, ⟨235, true, (4307/12500)⟩, ⟨58, true, (430979/1000000)⟩, ⟨14, true, (383867/1000000)⟩, ⟨38, true, (84187/250000)⟩, ⟨13, true, (76829/250000)⟩, ⟨28, true, (68371/200000)⟩, ⟨27, true, (147839/500000)⟩, ⟨24, true, (181951/500000)⟩, ⟨289, true, (36851/50000)⟩, ⟨249, true, (354359/500000)⟩, ⟨124, true, (354359/500000)⟩, ⟨35, true, (88691/125000)⟩, ⟨457, true, (63253/500000)⟩, ⟨367, true, (16353/125000)⟩, ⟨67, true, (54839/500000)⟩, ⟨37, true, (358389/1000000)⟩, ⟨278, true, (3573/15625)⟩, ⟨478, true, (57749/500000)⟩, ⟨179, true, (144239/1000000)⟩, ⟨78, false, (372471/1000000)⟩, ⟨689, false, (309391/500000)⟩, ⟨246, true, (7121/50000)⟩, ⟨468, true, (71009/500000)⟩, ⟨17, true, (197867/1000000)⟩, ⟨16, true, (30329/250000)⟩, ⟨27, false, (461513/1000000)⟩, ⟨678, true, (13717/100000)⟩, ⟨378, true, (155693/1000000)⟩, ⟨356, false, (271601/500000)⟩, ⟨167, true, (156617/1000000)⟩, ⟨467, true, (27217/250000)⟩, ⟨489, true, (1253/10000)⟩, ⟨345, true, (73863/500000)⟩, ⟨278, false, (26889/62500)⟩, ⟨279, true, (344413/1000000)⟩, ⟨239, true, (40719/125000)⟩, ⟨89, true, (4581/10000)⟩, ⟨247, true, (4059/25000)⟩, ⟨129, true, (6539/50000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 31, 32, 34, 35, 36, 38, 40, 41, 42, 45, 47, 48, 51, 52, 54, 55, 56, 58, 61, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [20, 38, 67], ⟨456, true, (164187/500000)⟩⟩, ⟨.polynomial 81, [70, 26, 67], ⟨148, true, (150749/500000)⟩⟩, ⟨.polynomial 82, [68, 28, 67], ⟨189, true, (330239/1000000)⟩⟩, ⟨.polynomial 1, [22, 86, 89, 12, 61], ⟨56, true, (48287/250000)⟩⟩, ⟨.polynomial 2, [92, 20, 17, 50, 56], ⟨29, true, (136391/1000000)⟩⟩, ⟨.polynomial 83, [23, 82, 34, 51, 58], ⟨126, true, (12179/125000)⟩⟩, ⟨.polynomial 84, [51, 83, 23, 84, 8], ⟨246, true, (148379/1000000)⟩⟩, ⟨.polynomial 85, [85, 23, 84, 31, 9], ⟨268, true, (10281/62500)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (10281/62500)⟩, ⟨246, true, (148379/1000000)⟩, ⟨126, true, (12179/125000)⟩, ⟨29, true, (136391/1000000)⟩, ⟨56, true, (48287/250000)⟩, ⟨189, true, (330239/1000000)⟩, ⟨148, true, (150749/500000)⟩, ⟨456, true, (164187/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [27, 84, 19, 48, 68], ⟨358, true, (71971/500000)⟩⟩, ⟨.polynomial 11, [28, 76, 5, 83, 45], ⟨57, true, (9659/62500)⟩⟩, ⟨.polynomial 99, [55, 75, 52, 35, 51], ⟨479, true, (127557/1000000)⟩⟩, ⟨.polynomial 100, [15, 76, 53, 77, 52], ⟨179, true, (3731/25000)⟩⟩, ⟨.polynomial 17, [93, 51, 28, 88, 62], ⟨248, true, (59263/500000)⟩⟩, ⟨.polynomial 18, [8, 10, 97, 29, 68], ⟨129, true, (137729/1000000)⟩⟩, ⟨.polynomial 24, [32, 97, 12, 101, 1, 46, 66], ⟨46, true, (4077/31250)⟩⟩, ⟨.polynomial 101, [12, 102, 31, 47, 1, 98, 67], ⟨69, true, (5003/31250)⟩⟩]
def state28 : List Endpoint := [⟨69, true, (5003/31250)⟩, ⟨46, true, (4077/31250)⟩, ⟨129, true, (137729/1000000)⟩, ⟨248, true, (59263/500000)⟩, ⟨179, true, (3731/25000)⟩, ⟨479, true, (127557/1000000)⟩, ⟨57, true, (9659/62500)⟩, ⟨358, true, (71971/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [14, 30, 19, 101, 3, 47, 70], ⟨78, true, (8863/50000)⟩⟩, ⟨.polynomial 102, [88, 40, 8, 102, 93, 7, 44], ⟨345, true, (164011/1000000)⟩⟩, ⟨.polynomial 27, [98, 62, 95, 27, 23, 101, 80], ⟨569, true, (115511/500000)⟩⟩, ⟨.polynomial 28, [97, 63, 61, 102, 96, 2, 81], ⟨679, true, (86811/500000)⟩⟩, ⟨.polynomial 29, [106, 26, 103, 28, 31, 100, 83], ⟨368, true, (151419/1000000)⟩⟩, ⟨.polynomial 32, [18, 103, 37, 94, 7, 0, 73], ⟨369, true, (36163/250000)⟩⟩, ⟨.polynomial 87, [103, 10, 22, 26, 65, 88, 73], ⟨137, true, (187167/1000000)⟩⟩, ⟨.polynomial 103, [30, 11, 93, 27, 28, 92, 76], ⟨157, true, (147209/1000000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (147209/1000000)⟩, ⟨137, true, (187167/1000000)⟩, ⟨369, true, (36163/250000)⟩, ⟨368, true, (151419/1000000)⟩, ⟨679, true, (86811/500000)⟩, ⟨569, true, (115511/500000)⟩, ⟨345, true, (164011/1000000)⟩, ⟨78, true, (8863/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 88, [42, 107, 34, 16, 112, 54, 88], ⟨168, true, (10469/50000)⟩⟩, ⟨.polynomial 89, [32, 90, 95, 49, 30, 50, 78], ⟨578, true, (120633/1000000)⟩⟩, ⟨.polynomial 90, [41, 14, 36, 68, 114, 15, 80], ⟨79, true, (228101/1000000)⟩⟩, ⟨.polynomial 104, [20, 92, 65, 43, 105, 66, 55], ⟨247, true, (170803/1000000)⟩⟩, ⟨.polynomial 39, [115, 111, 20], ⟨28, true, (10953/31250)⟩⟩, ⟨.polynomial 41, [115, 112, 8], ⟨38, true, (337419/1000000)⟩⟩, ⟨.polynomial 105, [116, 14, 8], ⟨39, true, (99437/250000)⟩⟩, ⟨.polynomial 43, [21, 14, 5], ⟨58, true, (452437/1000000)⟩⟩]
def state30 : List Endpoint := [⟨58, true, (452437/1000000)⟩, ⟨39, true, (99437/250000)⟩, ⟨38, true, (337419/1000000)⟩, ⟨28, true, (10953/31250)⟩, ⟨247, true, (170803/1000000)⟩, ⟨79, true, (228101/1000000)⟩, ⟨578, true, (120633/1000000)⟩, ⟨168, true, (10469/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨58, true, (452437/1000000)⟩, ⟨39, true, (99437/250000)⟩, ⟨38, true, (337419/1000000)⟩, ⟨28, true, (10953/31250)⟩, ⟨247, true, (170803/1000000)⟩, ⟨79, true, (228101/1000000)⟩, ⟨578, true, (120633/1000000)⟩, ⟨168, true, (10469/50000)⟩, ⟨157, true, (147209/1000000)⟩, ⟨137, true, (187167/1000000)⟩, ⟨679, true, (86811/500000)⟩, ⟨569, true, (115511/500000)⟩, ⟨345, true, (164011/1000000)⟩, ⟨78, true, (8863/50000)⟩, ⟨46, true, (4077/31250)⟩, ⟨129, true, (137729/1000000)⟩, ⟨248, true, (59263/500000)⟩, ⟨179, true, (3731/25000)⟩, ⟨479, true, (127557/1000000)⟩, ⟨358, true, (71971/500000)⟩, ⟨268, true, (10281/62500)⟩, ⟨246, true, (148379/1000000)⟩, ⟨126, true, (12179/125000)⟩, ⟨148, true, (150749/500000)⟩, ⟨456, true, (164187/500000)⟩, ⟨389, true, (341693/1000000)⟩, ⟨356, true, (39603/125000)⟩, ⟨279, false, (109193/200000)⟩, ⟨14, true, (383867/1000000)⟩, ⟨13, true, (76829/250000)⟩, ⟨289, true, (36851/50000)⟩, ⟨249, true, (354359/500000)⟩, ⟨124, true, (354359/500000)⟩, ⟨35, true, (88691/125000)⟩, ⟨367, true, (16353/125000)⟩, ⟨67, true, (54839/500000)⟩, ⟨278, true, (3573/15625)⟩, ⟨478, true, (57749/500000)⟩, ⟨468, true, (71009/500000)⟩, ⟨17, true, (197867/1000000)⟩, ⟨27, false, (461513/1000000)⟩, ⟨678, true, (13717/100000)⟩, ⟨378, true, (155693/1000000)⟩, ⟨167, true, (156617/1000000)⟩, ⟨467, true, (27217/250000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 30, 31, 32, 33, 34, 42, 44, 48, 49, 50, 51, 53, 54, 56, 57, 62, 63, 65, 66, 67, 69, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 91, [13, 5, 63], ⟨89, true, (498361/1000000)⟩⟩, ⟨.polynomial 93, [53, 5, 68], ⟨127, false, (6059/10000)⟩⟩, ⟨.polynomial 106, [23, 53, 77], ⟨469, false, (313129/500000)⟩⟩, ⟨.polynomial 47, [81, 78, 14], ⟨259, true, (208511/500000)⟩⟩, ⟨.polynomial 48, [26, 80, 47], ⟨127, true, (347049/1000000)⟩⟩, ⟨.polynomial 49, [81, 80, 15], ⟨279, true, (179811/500000)⟩⟩, ⟨.polynomial 107, [26, 81, 55], ⟨689, false, (610141/1000000)⟩⟩, ⟨.polynomial 94, [1, 56, 70], ⟨278, false, (83003/200000)⟩⟩]
def state31 : List Endpoint := [⟨278, false, (83003/200000)⟩, ⟨689, false, (610141/1000000)⟩, ⟨279, true, (179811/500000)⟩, ⟨127, true, (347049/1000000)⟩, ⟨259, true, (208511/500000)⟩, ⟨469, false, (313129/500000)⟩, ⟨127, false, (6059/10000)⟩, ⟨89, true, (498361/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 95, [52, 26, 18], ⟨469, true, (410047/1000000)⟩⟩, ⟨.polynomial 52, [73, 26, 72], ⟨189, true, (8381/25000)⟩⟩, ⟨.polynomial 53, [51, 20, 73], ⟨689, true, (25237/62500)⟩⟩, ⟨.polynomial 57, [34, 56], ⟨489, true, (126269/1000000)⟩⟩, ⟨.polynomial 97, [24], ⟨135, false, (835989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [53, 89, 48, 98, 15, 92, 55], ⟨368, true, (77443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 34, 95, 99, 42, 46, 37], ⟨146, true, (199739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 35, 96, 100, 98, 19, 52], ⟨467, true, (55387/500000)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (55387/500000)⟩, ⟨146, true, (199739/500000)⟩, ⟨368, true, (77443/500000)⟩, ⟨135, false, (835989/1000000)⟩, ⟨489, true, (126269/1000000)⟩, ⟨689, true, (25237/62500)⟩, ⟨189, true, (8381/25000)⟩, ⟨469, true, (410047/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [76, 36, 97, 101, 55, 11, 80], ⟨167, true, (21361/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 3, 98, 101, 50, 17], ⟨56, true, (98391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 4, 99, 102, 75, 37], ⟨356, false, (108459/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [74, 37, 24, 102, 21, 93, 44], ⟨378, true, (161269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [75, 38, 25, 103, 101, 58, 9], ⟨678, true, (143391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [74, 84, 26, 34, 81, 80], ⟨27, false, (461239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 7, 44, 43, 18, 90, 88], ⟨569, true, (30229/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [74, 14, 98, 44, 109, 51, 105], ⟨16, true, (124177/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (124177/1000000)⟩, ⟨569, true, (30229/125000)⟩, ⟨27, false, (461239/1000000)⟩, ⟨678, true, (143391/1000000)⟩, ⟨378, true, (161269/1000000)⟩, ⟨356, false, (108459/200000)⟩, ⟨56, true, (98391/500000)⟩, ⟨167, true, (21361/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [75, 15, 99, 45, 56, 39], ⟨126, true, (99519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 43, 19, 29, 111, 53, 107], ⟨17, true, (213559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [24, 9, 102, 1, 42, 49, 63], ⟨468, true, (144901/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [54, 37, 102, 103, 31, 58], ⟨246, true, (74909/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [77, 91, 22, 64, 31, 81], ⟨78, false, (71381/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [78, 92, 23, 65, 60, 17], ⟨479, true, (64151/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,9, true⟩, [79, 93, 24, 66, 45, 20], ⟨179, true, (76857/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 39, 40, 103, 105, 100, 54], ⟨478, true, (58097/500000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (58097/500000)⟩, ⟨179, true, (76857/500000)⟩, ⟨479, true, (64151/500000)⟩, ⟨78, false, (71381/200000)⟩, ⟨246, true, (74909/500000)⟩, ⟨468, true, (144901/1000000)⟩, ⟨17, true, (213559/1000000)⟩, ⟨126, true, (99519/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨478, true, (58097/500000)⟩, ⟨179, true, (76857/500000)⟩, ⟨479, true, (64151/500000)⟩, ⟨78, false, (71381/200000)⟩, ⟨246, true, (74909/500000)⟩, ⟨468, true, (144901/1000000)⟩, ⟨17, true, (213559/1000000)⟩, ⟨126, true, (99519/1000000)⟩, ⟨16, true, (124177/1000000)⟩, ⟨569, true, (30229/125000)⟩, ⟨27, false, (461239/1000000)⟩, ⟨678, true, (143391/1000000)⟩, ⟨378, true, (161269/1000000)⟩, ⟨356, false, (108459/200000)⟩, ⟨56, true, (98391/500000)⟩, ⟨167, true, (21361/125000)⟩, ⟨467, true, (55387/500000)⟩, ⟨368, true, (77443/500000)⟩, ⟨489, true, (126269/1000000)⟩, ⟨278, false, (83003/200000)⟩, ⟨689, false, (610141/1000000)⟩, ⟨279, true, (179811/500000)⟩, ⟨469, false, (313129/500000)⟩, ⟨89, true, (498361/1000000)⟩, ⟨39, true, (99437/250000)⟩, ⟨38, true, (337419/1000000)⟩, ⟨28, true, (10953/31250)⟩, ⟨247, true, (170803/1000000)⟩, ⟨578, true, (120633/1000000)⟩, ⟨168, true, (10469/50000)⟩, ⟨157, true, (147209/1000000)⟩, ⟨679, true, (86811/500000)⟩, ⟨345, true, (164011/1000000)⟩, ⟨78, true, (8863/50000)⟩, ⟨46, true, (4077/31250)⟩, ⟨129, true, (137729/1000000)⟩, ⟨248, true, (59263/500000)⟩, ⟨268, true, (10281/62500)⟩, ⟨456, true, (164187/500000)⟩, ⟨356, true, (39603/125000)⟩, ⟨13, true, (76829/250000)⟩, ⟨289, true, (36851/50000)⟩, ⟨35, true, (88691/125000)⟩, ⟨367, true, (16353/125000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 25, 26, 29, 31, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 47, 48, 52, 56, 58, 61, 62, 65, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 64, 43, 71, 42, 14], ⟨57, true, (77713/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [23, 32, 3, 17, 37, 38, 42], ⟨278, true, (7417/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 65, 30, 32, 44, 42, 27], ⟨37, true, (181827/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 66, 31, 33, 17, 11, 83], ⟨67, true, (111061/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 67, 32, 34, 43, 74, 21], ⟨367, true, (66649/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [25, 67, 36, 16, 43, 73, 72], ⟨457, true, (32219/250000)⟩⟩, ⟨.polynomial 60, [2, 70], ⟨35, true, (710911/1000000)⟩⟩, ⟨.polynomial 61, [82, 23], ⟨124, true, (22207/31250)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (22207/31250)⟩, ⟨35, true, (710911/1000000)⟩, ⟨457, true, (32219/250000)⟩, ⟨367, true, (66649/500000)⟩, ⟨67, true, (111061/1000000)⟩, ⟨37, true, (181827/500000)⟩, ⟨278, true, (7417/31250)⟩, ⟨57, true, (77713/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [83, 24], ⟨249, true, (22207/31250)⟩⟩, ⟨.polynomial 63, [84, 20], ⟨289, true, (743241/1000000)⟩⟩, ⟨.polynomial 64, [94, 44, 14], ⟨24, true, (186641/500000)⟩⟩, ⟨.polynomial 65, [95, 7, 86], ⟨27, true, (297061/1000000)⟩⟩, ⟨.polynomial 67, [95, 20, 82], ⟨13, true, (310177/1000000)⟩⟩, ⟨.polynomial 68, [96, 93, 30], ⟨38, true, (170443/500000)⟩⟩, ⟨.polynomial 69, [96, 20, 80], ⟨14, true, (399559/1000000)⟩⟩, ⟨.polynomial 98, [14, 48, 43], ⟨58, true, (453319/1000000)⟩⟩]
def state36 : List Endpoint := [⟨58, true, (453319/1000000)⟩, ⟨14, true, (399559/1000000)⟩, ⟨38, true, (170443/500000)⟩, ⟨13, true, (310177/1000000)⟩, ⟨27, true, (297061/1000000)⟩, ⟨24, true, (186641/500000)⟩, ⟨289, true, (743241/1000000)⟩, ⟨249, true, (22207/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 71, [43, 92, 10], ⟨245, true, (392679/1000000)⟩⟩, ⟨.polynomial 108, [67, 21, 91], ⟨469, false, (624819/1000000)⟩⟩, ⟨.polynomial 73, [95, 92, 27], ⟨259, true, (53479/125000)⟩⟩, ⟨.polynomial 74, [26, 94, 34], ⟨127, true, (363407/1000000)⟩⟩, ⟨.polynomial 75, [27, 57, 49], ⟨128, true, (94679/200000)⟩⟩, ⟨.polynomial 77, [69, 19, 83], ⟨279, false, (537293/1000000)⟩⟩, ⟨.polynomial 78, [93, 17, 86], ⟨356, true, (159649/500000)⟩⟩, ⟨.polynomial 79, [35, 92, 85], ⟨389, true, (347269/1000000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (347269/1000000)⟩, ⟨356, true, (159649/500000)⟩, ⟨279, false, (537293/1000000)⟩, ⟨128, true, (94679/200000)⟩, ⟨127, true, (363407/1000000)⟩, ⟨259, true, (53479/125000)⟩, ⟨469, false, (624819/1000000)⟩, ⟨245, true, (392679/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 80, [18, 40, 88], ⟨456, true, (6653/20000)⟩⟩, ⟨.polynomial 81, [91, 25, 88], ⟨148, true, (151097/500000)⟩⟩, ⟨.polynomial 82, [89, 27, 88], ⟨189, true, (169857/500000)⟩⟩, ⟨.polynomial 1, [20, 107, 110, 11, 82], ⟨56, true, (39433/200000)⟩⟩, ⟨.polynomial 2, [113, 18, 54, 63, 77], ⟨29, true, (70691/500000)⟩⟩, ⟨.polynomial 83, [21, 103, 33, 64, 79], ⟨126, true, (6247/62500)⟩⟩, ⟨.polynomial 84, [57, 104, 21, 105, 8], ⟨246, true, (76283/500000)⟩⟩, ⟨.polynomial 85, [106, 21, 105, 29, 9], ⟨268, true, (169729/1000000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (169729/1000000)⟩, ⟨246, true, (76283/500000)⟩, ⟨126, true, (6247/62500)⟩, ⟨29, true, (70691/500000)⟩, ⟨56, true, (39433/200000)⟩, ⟨189, true, (169857/500000)⟩, ⟨148, true, (151097/500000)⟩, ⟨456, true, (6653/20000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 6, [25, 105, 18, 64, 89], ⟨358, true, (151767/1000000)⟩⟩, ⟨.polynomial 11, [26, 97, 5, 104, 46], ⟨57, true, (155729/1000000)⟩⟩, ⟨.polynomial 99, [61, 96, 55, 34, 53], ⟨479, true, (1737/12500)⟩⟩, ⟨.polynomial 100, [15, 97, 56, 98, 54], ⟨179, true, (81011/500000)⟩⟩, ⟨.polynomial 17, [114, 54, 26, 109, 83], ⟨248, true, (23903/200000)⟩⟩, ⟨.polynomial 18, [8, 10, 118, 27, 89], ⟨129, true, (71027/500000)⟩⟩, ⟨.polynomial 24, [30, 118, 12, 122, 1, 46, 87], ⟨46, true, (8207/62500)⟩⟩, ⟨.polynomial 101, [12, 123, 29, 47, 1, 119, 88], ⟨69, true, (165111/1000000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (165111/1000000)⟩, ⟨46, true, (8207/62500)⟩, ⟨129, true, (71027/500000)⟩, ⟨248, true, (23903/200000)⟩, ⟨179, true, (81011/500000)⟩, ⟨479, true, (1737/12500)⟩, ⟨57, true, (155729/1000000)⟩, ⟨358, true, (151767/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨69, true, (165111/1000000)⟩, ⟨46, true, (8207/62500)⟩, ⟨129, true, (71027/500000)⟩, ⟨248, true, (23903/200000)⟩, ⟨179, true, (81011/500000)⟩, ⟨479, true, (1737/12500)⟩, ⟨57, true, (155729/1000000)⟩, ⟨358, true, (151767/1000000)⟩, ⟨268, true, (169729/1000000)⟩, ⟨246, true, (76283/500000)⟩, ⟨126, true, (6247/62500)⟩, ⟨189, true, (169857/500000)⟩, ⟨148, true, (151097/500000)⟩, ⟨456, true, (6653/20000)⟩, ⟨389, true, (347269/1000000)⟩, ⟨356, true, (159649/500000)⟩, ⟨128, true, (94679/200000)⟩, ⟨127, true, (363407/1000000)⟩, ⟨259, true, (53479/125000)⟩, ⟨469, false, (624819/1000000)⟩, ⟨245, true, (392679/1000000)⟩, ⟨58, true, (453319/1000000)⟩, ⟨14, true, (399559/1000000)⟩, ⟨38, true, (170443/500000)⟩, ⟨13, true, (310177/1000000)⟩, ⟨27, true, (297061/1000000)⟩, ⟨24, true, (186641/500000)⟩, ⟨289, true, (743241/1000000)⟩, ⟨249, true, (22207/31250)⟩, ⟨124, true, (22207/31250)⟩, ⟨35, true, (710911/1000000)⟩, ⟨367, true, (66649/500000)⟩, ⟨67, true, (111061/1000000)⟩, ⟨37, true, (181827/500000)⟩, ⟨478, true, (58097/500000)⟩, ⟨78, false, (71381/200000)⟩, ⟨468, true, (144901/1000000)⟩, ⟨17, true, (213559/1000000)⟩, ⟨27, false, (461239/1000000)⟩, ⟨678, true, (143391/1000000)⟩, ⟨378, true, (161269/1000000)⟩, ⟨167, true, (21361/125000)⟩, ⟨467, true, (55387/500000)⟩, ⟨368, true, (77443/500000)⟩, ⟨489, true, (126269/1000000)⟩, ⟨689, false, (610141/1000000)⟩, ⟨279, true, (179811/500000)⟩, ⟨89, true, (498361/1000000)⟩, ⟨39, true, (99437/250000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 40, 43, 45, 46, 50, 51, 52, 55, 56, 57, 58, 60, 61, 63, 64, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [12, 25, 16, 87, 3, 37, 56], ⟨78, true, (45797/250000)⟩⟩, ⟨.polynomial 102, [74, 34, 8, 88, 79, 7, 36], ⟨345, true, (174883/1000000)⟩⟩, ⟨.polynomial 27, [84, 49, 81, 23, 20, 87, 66], ⟨569, true, (244459/1000000)⟩⟩, ⟨.polynomial 28, [83, 50, 49, 88, 82, 2, 67], ⟨679, true, (184503/1000000)⟩⟩, ⟨.polynomial 32, [15, 88, 31, 79, 6, 47, 58], ⟨369, true, (9237/62500)⟩⟩, ⟨.polynomial 109, [72, 14, 32, 47, 51, 41, 24], ⟨278, true, (59469/250000)⟩⟩, ⟨.polynomial 110, [29, 10, 20, 43, 54, 74, 63], ⟨137, true, (201753/1000000)⟩⟩, ⟨.polynomial 103, [27, 11, 79, 24, 25, 78, 62], ⟨157, true, (158139/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (158139/1000000)⟩, ⟨137, true, (201753/1000000)⟩, ⟨278, true, (59469/250000)⟩, ⟨369, true, (9237/62500)⟩, ⟨679, true, (184503/1000000)⟩, ⟨569, true, (244459/1000000)⟩, ⟨345, true, (174883/1000000)⟩, ⟨78, true, (45797/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 88, [37, 93, 30, 16, 98, 44, 74], ⟨168, true, (13557/62500)⟩⟩, ⟨.polynomial 89, [29, 76, 81, 3, 27, 43, 64], ⟨578, true, (124883/1000000)⟩⟩, ⟨.polynomial 90, [36, 14, 32, 56, 100, 15, 66], ⟨79, true, (249617/1000000)⟩⟩, ⟨.polynomial 104, [20, 78, 53, 38, 91, 55, 56], ⟨247, true, (1109/6250)⟩⟩, ⟨.polynomial 39, [101, 97, 20], ⟨28, true, (355729/1000000)⟩⟩, ⟨.polynomial 105, [101, 13, 8], ⟨39, true, (405903/1000000)⟩⟩, ⟨.polynomial 43, [20, 13, 4], ⟨58, true, (2319/5000)⟩⟩, ⟨.polynomial 91, [14, 4, 82], ⟨89, true, (105161/200000)⟩⟩]
def state41 : List Endpoint := [⟨89, true, (105161/200000)⟩, ⟨58, true, (2319/5000)⟩, ⟨39, true, (405903/1000000)⟩, ⟨28, true, (355729/1000000)⟩, ⟨247, true, (1109/6250)⟩, ⟨79, true, (249617/1000000)⟩, ⟨578, true, (124883/1000000)⟩, ⟨168, true, (13557/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 93, [72, 4, 87], ⟨127, false, (599263/1000000)⟩⟩, ⟨.polynomial 106, [26, 72, 96], ⟨469, false, (622071/1000000)⟩⟩, ⟨.polynomial 47, [100, 97, 15], ⟨259, true, (430459/1000000)⟩⟩, ⟨.polynomial 48, [29, 99, 60], ⟨127, true, (1137/3125)⟩⟩, ⟨.polynomial 49, [100, 99, 16], ⟨279, true, (370503/1000000)⟩⟩, ⟨.polynomial 94, [0, 74, 88], ⟨278, false, (202067/500000)⟩⟩, ⟨.polynomial 94, [16, 75, 89], ⟨279, false, (536761/1000000)⟩⟩, ⟨.polynomial 95, [65, 28, 19], ⟨469, true, (434237/1000000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (434237/1000000)⟩, ⟨279, false, (536761/1000000)⟩, ⟨278, false, (202067/500000)⟩, ⟨279, true, (370503/1000000)⟩, ⟨127, true, (1137/3125)⟩, ⟨259, true, (430459/1000000)⟩, ⟨469, false, (622071/1000000)⟩, ⟨127, false, (599263/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [92, 28, 91], ⟨189, true, (174011/500000)⟩⟩, ⟨.polynomial 53, [64, 21, 92], ⟨689, true, (210447/500000)⟩⟩, ⟨.polynomial 57, [38, 75], ⟨489, true, (791/6250)⟩⟩, ⟨.polynomial 111, [2, 78], ⟨149, true, (12613/100000)⟩⟩, ⟨.polynomial 97, [26], ⟨135, false, (825117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [67, 109, 61, 118, 52, 112, 69], ⟨368, true, (78373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 38, 115, 119, 52, 59, 42], ⟨146, true, (406059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 39, 116, 120, 118, 19, 65], ⟨467, true, (112073/1000000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (112073/1000000)⟩, ⟨146, true, (406059/1000000)⟩, ⟨368, true, (78373/500000)⟩, ⟨135, false, (825117/1000000)⟩, ⟨149, true, (12613/100000)⟩, ⟨489, true, (791/6250)⟩, ⟨689, true, (210447/500000)⟩, ⟨189, true, (174011/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [96, 40, 117, 121, 69, 12, 100], ⟨167, true, (11249/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [93, 3, 118, 121, 63, 18], ⟨56, true, (9947/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [94, 4, 119, 122, 95, 41], ⟨356, false, (54097/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [94, 40, 24, 122, 58, 113, 49], ⟨378, true, (16603/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [95, 41, 25, 123, 121, 72, 10], ⟨678, true, (147621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [94, 104, 26, 36, 101, 100], ⟨27, false, (115273/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [94, 7, 48, 47, 19, 110, 108], ⟨569, true, (250557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [94, 15, 118, 48, 129, 61, 125], ⟨16, true, (125859/1000000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (125859/1000000)⟩, ⟨569, true, (250557/1000000)⟩, ⟨27, false, (115273/250000)⟩, ⟨678, true, (147621/1000000)⟩, ⟨378, true, (16603/100000)⟩, ⟨356, false, (54097/100000)⟩, ⟨56, true, (9947/50000)⟩, ⟨167, true, (11249/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨16, true, (125859/1000000)⟩, ⟨569, true, (250557/1000000)⟩, ⟨27, false, (115273/250000)⟩, ⟨678, true, (147621/1000000)⟩, ⟨378, true, (16603/100000)⟩, ⟨356, false, (54097/100000)⟩, ⟨56, true, (9947/50000)⟩, ⟨167, true, (11249/62500)⟩, ⟨467, true, (112073/1000000)⟩, ⟨146, true, (406059/1000000)⟩, ⟨368, true, (78373/500000)⟩, ⟨135, false, (825117/1000000)⟩, ⟨149, true, (12613/100000)⟩, ⟨489, true, (791/6250)⟩, ⟨689, true, (210447/500000)⟩, ⟨189, true, (174011/500000)⟩, ⟨469, true, (434237/1000000)⟩, ⟨279, false, (536761/1000000)⟩, ⟨278, false, (202067/500000)⟩, ⟨279, true, (370503/1000000)⟩, ⟨469, false, (622071/1000000)⟩, ⟨127, false, (599263/1000000)⟩, ⟨89, true, (105161/200000)⟩, ⟨39, true, (405903/1000000)⟩, ⟨28, true, (355729/1000000)⟩, ⟨247, true, (1109/6250)⟩, ⟨578, true, (124883/1000000)⟩, ⟨168, true, (13557/62500)⟩, ⟨157, true, (158139/1000000)⟩, ⟨137, true, (201753/1000000)⟩, ⟨278, true, (59469/250000)⟩, ⟨679, true, (184503/1000000)⟩, ⟨345, true, (174883/1000000)⟩, ⟨78, true, (45797/250000)⟩, ⟨46, true, (8207/62500)⟩, ⟨129, true, (71027/500000)⟩, ⟨248, true, (23903/200000)⟩, ⟨479, true, (1737/12500)⟩, ⟨246, true, (76283/500000)⟩, ⟨148, true, (151097/500000)⟩, ⟨456, true, (6653/20000)⟩, ⟨356, true, (159649/500000)⟩, ⟨14, true, (399559/1000000)⟩, ⟨38, true, (170443/500000)⟩, ⟨13, true, (310177/1000000)⟩, ⟨289, true, (743241/1000000)⟩, ⟨249, true, (22207/31250)⟩, ⟨124, true, (22207/31250)⟩, ⟨35, true, (710911/1000000)⟩, ⟨367, true, (66649/500000)⟩, ⟨478, true, (58097/500000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 39, 41, 42, 43, 45, 49, 52, 53, 55, 62, 63, 64, 67, 68, 69, 70, 71, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 16, 81, 38, 47, 35], ⟨126, true, (101149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 38, 20, 26, 93, 43, 89], ⟨17, true, (55977/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [59, 39, 21, 27, 60, 14], ⟨147, false, (294661/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [24, 10, 85, 2, 39, 42, 53], ⟨468, true, (18257/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [21, 35, 85, 86, 29, 50], ⟨246, true, (153867/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [22, 36, 86, 87, 35, 50], ⟨268, true, (169989/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [23, 37, 87, 88, 64, 3, 18], ⟨146, false, (597531/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [24, 38, 88, 89, 63, 77, 22], ⟨168, false, (466193/1000000)⟩⟩]
def state45 : List Endpoint := [⟨168, false, (466193/1000000)⟩, ⟨146, false, (597531/1000000)⟩, ⟨268, true, (169989/1000000)⟩, ⟨246, true, (153867/1000000)⟩, ⟨468, true, (18257/125000)⟩, ⟨147, false, (294661/1000000)⟩, ⟨17, true, (55977/250000)⟩, ⟨126, true, (101149/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [63, 22, 89, 2, 63], ⟨689, false, (75581/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [64, 78, 28, 39, 33, 68], ⟨78, false, (346001/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,9, true⟩, [65, 79, 29, 40, 45, 25], ⟨179, true, (512/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 39, 40, 89, 91, 86, 50], ⟨478, true, (58289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 83, 61, 90, 60, 18], ⟨57, true, (31283/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [33, 44, 50, 21, 49, 7, 58], ⟨278, true, (243161/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [66, 84, 40, 42, 62, 58, 57], ⟨37, true, (183451/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [67, 85, 41, 43, 21, 15, 102], ⟨67, true, (111793/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (111793/1000000)⟩, ⟨37, true, (183451/500000)⟩, ⟨278, true, (243161/1000000)⟩, ⟨57, true, (31283/200000)⟩, ⟨478, true, (58289/500000)⟩, ⟨179, true, (512/3125)⟩, ⟨78, false, (346001/1000000)⟩, ⟨689, false, (75581/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 86, 42, 44, 57, 93, 26], ⟨367, true, (26983/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [8, 86, 48, 20, 57, 92, 91], ⟨457, true, (6493/50000)⟩⟩, ⟨.polynomial 60, [2, 89], ⟨35, true, (711643/1000000)⟩⟩, ⟨.polynomial 61, [101, 27], ⟨124, true, (711923/1000000)⟩⟩, ⟨.polynomial 62, [102, 28], ⟨249, true, (711923/1000000)⟩⟩, ⟨.polynomial 63, [103, 24], ⟨289, true, (747471/1000000)⟩⟩, ⟨.polynomial 64, [113, 56, 17], ⟨24, true, (378179/1000000)⟩⟩, ⟨.polynomial 65, [114, 7, 105], ⟨27, true, (297793/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (297793/1000000)⟩, ⟨24, true, (378179/1000000)⟩, ⟨289, true, (747471/1000000)⟩, ⟨249, true, (711923/1000000)⟩, ⟨124, true, (711923/1000000)⟩, ⟨35, true, (711643/1000000)⟩, ⟨457, true, (6493/50000)⟩, ⟨367, true, (26983/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 0, [115, 111, 18], ⟨28, true, (355989/1000000)⟩⟩, ⟨.polynomial 67, [115, 25, 102], ⟨13, true, (311859/1000000)⟩⟩, ⟨.polynomial 68, [116, 113, 36], ⟨38, true, (171373/500000)⟩⟩, ⟨.polynomial 69, [116, 25, 100], ⟨14, true, (102477/250000)⟩⟩, ⟨.polynomial 98, [15, 61, 54], ⟨58, true, (232243/500000)⟩⟩, ⟨.polynomial 71, [54, 112, 11], ⟨245, true, (4003/10000)⟩⟩, ⟨.polynomial 108, [87, 25, 111], ⟨469, false, (62077/100000)⟩⟩, ⟨.polynomial 73, [115, 112, 32], ⟨259, true, (436557/1000000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (436557/1000000)⟩, ⟨469, false, (62077/100000)⟩, ⟨245, true, (4003/10000)⟩, ⟨58, true, (232243/500000)⟩, ⟨14, true, (102477/250000)⟩, ⟨38, true, (171373/500000)⟩, ⟨13, true, (311859/1000000)⟩, ⟨28, true, (355989/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨259, true, (436557/1000000)⟩, ⟨469, false, (62077/100000)⟩, ⟨245, true, (4003/10000)⟩, ⟨58, true, (232243/500000)⟩, ⟨14, true, (102477/250000)⟩, ⟨38, true, (171373/500000)⟩, ⟨13, true, (311859/1000000)⟩, ⟨28, true, (355989/1000000)⟩, ⟨27, true, (297793/1000000)⟩, ⟨24, true, (378179/1000000)⟩, ⟨289, true, (747471/1000000)⟩, ⟨249, true, (711923/1000000)⟩, ⟨124, true, (711923/1000000)⟩, ⟨35, true, (711643/1000000)⟩, ⟨457, true, (6493/50000)⟩, ⟨367, true, (26983/200000)⟩, ⟨67, true, (111793/1000000)⟩, ⟨37, true, (183451/500000)⟩, ⟨278, true, (243161/1000000)⟩, ⟨478, true, (58289/500000)⟩, ⟨179, true, (512/3125)⟩, ⟨78, false, (346001/1000000)⟩, ⟨689, false, (75581/125000)⟩, ⟨168, false, (466193/1000000)⟩, ⟨146, false, (597531/1000000)⟩, ⟨268, true, (169989/1000000)⟩, ⟨246, true, (153867/1000000)⟩, ⟨468, true, (18257/125000)⟩, ⟨17, true, (55977/250000)⟩, ⟨126, true, (101149/1000000)⟩, ⟨16, true, (125859/1000000)⟩, ⟨27, false, (115273/250000)⟩, ⟨678, true, (147621/1000000)⟩, ⟨378, true, (16603/100000)⟩, ⟨356, false, (54097/100000)⟩, ⟨167, true, (11249/62500)⟩, ⟨467, true, (112073/1000000)⟩, ⟨146, true, (406059/1000000)⟩, ⟨368, true, (78373/500000)⟩, ⟨489, true, (791/6250)⟩, ⟨278, false, (202067/500000)⟩, ⟨279, true, (370503/1000000)⟩, ⟨89, true, (105161/200000)⟩, ⟨39, true, (405903/1000000)⟩, ⟨247, true, (1109/6250)⟩, ⟨168, true, (13557/62500)⟩, ⟨679, true, (184503/1000000)⟩, ⟨345, true, (174883/1000000)⟩, ⟨129, true, (71027/500000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨389, false, (676603719331/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 45, 50, 51, 54, 55, 57, 59, 63, 64, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 74, [29, 80, 35], ⟨127, true, (374133/1000000)⟩⟩, ⟨.polynomial 75, [30, 26, 46], ⟨128, true, (9761/20000)⟩⟩, ⟨.polynomial 77, [55, 20, 69], ⟨279, false, (132869/250000)⟩⟩, ⟨.polynomial 78, [79, 18, 72], ⟨356, true, (64183/200000)⟩⟩, ⟨.polynomial 79, [37, 78, 71], ⟨389, true, (35203/100000)⟩⟩, ⟨.polynomial 80, [19, 41, 74], ⟨456, true, (334933/1000000)⟩⟩, ⟨.polynomial 81, [77, 25, 74], ⟨148, true, (151289/500000)⟩⟩, ⟨.polynomial 82, [75, 27, 74], ⟨189, true, (4373/12500)⟩⟩]
def state49 : List Endpoint := [⟨189, true, (4373/12500)⟩, ⟨148, true, (151289/500000)⟩, ⟨456, true, (334933/1000000)⟩, ⟨389, true, (35203/100000)⟩, ⟨356, true, (64183/200000)⟩, ⟨279, false, (132869/250000)⟩, ⟨128, true, (9761/20000)⟩, ⟨127, true, (374133/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 112, [40, 54, 75], ⟨689, true, (106281/250000)⟩⟩, ⟨.polynomial 1, [22, 94, 97, 12, 69], ⟨56, true, (199181/1000000)⟩⟩, ⟨.polynomial 2, [100, 20, 17, 58, 64], ⟨29, true, (144621/1000000)⟩⟩, ⟨.polynomial 83, [23, 90, 37, 59, 66], ⟨126, true, (101501/1000000)⟩⟩, ⟨.polynomial 84, [56, 91, 23, 92, 9], ⟨246, true, (19453/125000)⟩⟩, ⟨.polynomial 85, [93, 23, 92, 31, 10], ⟨268, true, (34669/200000)⟩⟩, ⟨.polynomial 6, [27, 92, 19, 61, 76], ⟨358, true, (31373/200000)⟩⟩, ⟨.polynomial 11, [28, 84, 5, 91, 49], ⟨57, true, (78291/500000)⟩⟩]
def state50 : List Endpoint := [⟨57, true, (78291/500000)⟩, ⟨358, true, (31373/200000)⟩, ⟨268, true, (34669/200000)⟩, ⟨246, true, (19453/125000)⟩, ⟨126, true, (101501/1000000)⟩, ⟨29, true, (144621/1000000)⟩, ⟨56, true, (199181/1000000)⟩, ⟨689, true, (106281/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 99, [60, 83, 57, 35, 56], ⟨479, true, (147709/1000000)⟩⟩, ⟨.polynomial 100, [16, 84, 58, 85, 57], ⟨179, true, (42839/250000)⟩⟩, ⟨.polynomial 17, [101, 57, 28, 96, 70], ⟨248, true, (15017/125000)⟩⟩, ⟨.polynomial 18, [8, 11, 105, 29, 76], ⟨129, true, (145641/1000000)⟩⟩, ⟨.polynomial 24, [32, 105, 13, 109, 1, 50, 74], ⟨46, true, (131837/1000000)⟩⟩, ⟨.polynomial 101, [13, 110, 31, 51, 1, 106, 75], ⟨69, true, (84397/500000)⟩⟩, ⟨.polynomial 25, [15, 30, 20, 109, 3, 50, 78], ⟨78, true, (186723/1000000)⟩⟩, ⟨.polynomial 102, [96, 40, 8, 110, 101, 7, 44], ⟨345, true, (182867/1000000)⟩⟩]
def state51 : List Endpoint := [⟨345, true, (182867/1000000)⟩, ⟨78, true, (186723/1000000)⟩, ⟨69, true, (84397/500000)⟩, ⟨46, true, (131837/1000000)⟩, ⟨129, true, (145641/1000000)⟩, ⟨248, true, (15017/125000)⟩, ⟨179, true, (42839/250000)⟩, ⟨479, true, (147709/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 27, [106, 66, 103, 27, 24, 109, 88], ⟨569, true, (252847/1000000)⟩⟩, ⟨.polynomial 28, [105, 67, 66, 110, 104, 2, 89], ⟨679, true, (191921/1000000)⟩⟩, ⟨.polynomial 32, [18, 110, 36, 101, 6, 64, 80], ⟨369, true, (30079/200000)⟩⟩, ⟨.polynomial 109, [94, 14, 37, 63, 68, 54, 28], ⟨278, true, (122717/500000)⟩⟩, ⟨.polynomial 113, [106, 16, 9, 103, 111, 65, 51], ⟨234, true, (125217/1000000)⟩⟩, ⟨.polynomial 110, [34, 11, 24, 57, 72, 97, 86], ⟨137, true, (212567/1000000)⟩⟩, ⟨.polynomial 103, [32, 12, 102, 29, 30, 101, 85], ⟨157, true, (82977/500000)⟩⟩, ⟨.polynomial 88, [43, 116, 35, 17, 121, 58, 97], ⟨168, true, (111007/500000)⟩⟩]
def state52 : List Endpoint := [⟨168, true, (111007/500000)⟩, ⟨157, true, (82977/500000)⟩, ⟨137, true, (212567/1000000)⟩, ⟨234, true, (125217/1000000)⟩, ⟨278, true, (122717/500000)⟩, ⟨369, true, (30079/200000)⟩, ⟨679, true, (191921/1000000)⟩, ⟨569, true, (252847/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 114, [122, 23, 12, 117, 118, 18, 55], ⟨29, true, (148441/1000000)⟩⟩, ⟨.polynomial 115, [39, 100, 119, 66, 76, 101, 54], ⟨139, true, (4751/20000)⟩⟩, ⟨.polynomial 89, [36, 101, 106, 6, 34, 53, 89], ⟨578, true, (127871/1000000)⟩⟩, ⟨.polynomial 90, [44, 17, 39, 76, 125, 18, 91], ⟨79, true, (66233/250000)⟩⟩, ⟨.polynomial 104, [23, 103, 72, 46, 116, 75, 58], ⟨247, true, (181947/1000000)⟩⟩, ⟨.polynomial 39, [126, 122, 23], ⟨28, true, (71869/200000)⟩⟩, ⟨.polynomial 105, [126, 16, 11], ⟨39, true, (412189/1000000)⟩⟩, ⟨.polynomial 43, [23, 16, 4], ⟨58, true, (58897/125000)⟩⟩]
def state53 : List Endpoint := [⟨58, true, (58897/125000)⟩, ⟨39, true, (412189/1000000)⟩, ⟨28, true, (71869/200000)⟩, ⟨247, true, (181947/1000000)⟩, ⟨79, true, (66233/250000)⟩, ⟨578, true, (127871/1000000)⟩, ⟨139, true, (4751/20000)⟩, ⟨29, true, (148441/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨58, true, (58897/125000)⟩, ⟨39, true, (412189/1000000)⟩, ⟨28, true, (71869/200000)⟩, ⟨247, true, (181947/1000000)⟩, ⟨79, true, (66233/250000)⟩, ⟨578, true, (127871/1000000)⟩, ⟨139, true, (4751/20000)⟩, ⟨29, true, (148441/1000000)⟩, ⟨168, true, (111007/500000)⟩, ⟨157, true, (82977/500000)⟩, ⟨137, true, (212567/1000000)⟩, ⟨234, true, (125217/1000000)⟩, ⟨278, true, (122717/500000)⟩, ⟨369, true, (30079/200000)⟩, ⟨679, true, (191921/1000000)⟩, ⟨569, true, (252847/1000000)⟩, ⟨345, true, (182867/1000000)⟩, ⟨78, true, (186723/1000000)⟩, ⟨46, true, (131837/1000000)⟩, ⟨129, true, (145641/1000000)⟩, ⟨248, true, (15017/125000)⟩, ⟨179, true, (42839/250000)⟩, ⟨479, true, (147709/1000000)⟩, ⟨358, true, (31373/200000)⟩, ⟨268, true, (34669/200000)⟩, ⟨246, true, (19453/125000)⟩, ⟨126, true, (101501/1000000)⟩, ⟨148, true, (151289/500000)⟩, ⟨456, true, (334933/1000000)⟩, ⟨389, true, (35203/100000)⟩, ⟨356, true, (64183/200000)⟩, ⟨14, true, (102477/250000)⟩, ⟨38, true, (171373/500000)⟩, ⟨13, true, (311859/1000000)⟩, ⟨289, true, (747471/1000000)⟩, ⟨249, true, (711923/1000000)⟩, ⟨124, true, (711923/1000000)⟩, ⟨35, true, (711643/1000000)⟩, ⟨367, true, (26983/200000)⟩, ⟨67, true, (111793/1000000)⟩, ⟨478, true, (58289/500000)⟩, ⟨146, false, (597531/1000000)⟩, ⟨468, true, (18257/125000)⟩, ⟨17, true, (55977/250000)⟩, ⟨27, false, (115273/250000)⟩, ⟨678, true, (147621/1000000)⟩, ⟨378, true, (16603/100000)⟩, ⟨167, true, (11249/62500)⟩, ⟨467, true, (112073/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 33, 34, 35, 36, 44, 45, 46, 50, 51, 52, 53, 55, 56, 59, 64, 67, 68, 71, 72, 73, 75, 76, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 91, [17, 4, 66], ⟨89, true, (108931/200000)⟩⟩, ⟨.polynomial 92, [84, 27, 75], ⟨123, true, (287501/1000000)⟩⟩, ⟨.polynomial 44, [85, 80, 15], ⟨239, true, (67279/200000)⟩⟩, ⟨.polynomial 93, [58, 6, 73], ⟨127, false, (148689/250000)⟩⟩, ⟨.polynomial 47, [85, 82, 19], ⟨259, true, (438847/1000000)⟩⟩, ⟨.polynomial 48, [31, 84, 52], ⟨127, true, (74897/200000)⟩⟩, ⟨.polynomial 49, [85, 84, 20], ⟨279, true, (377921/1000000)⟩⟩, ⟨.polynomial 94, [0, 59, 73], ⟨278, false, (99179/250000)⟩⟩]
def state54 : List Endpoint := [⟨278, false, (99179/250000)⟩, ⟨279, true, (377921/1000000)⟩, ⟨127, true, (74897/200000)⟩, ⟨259, true, (438847/1000000)⟩, ⟨127, false, (148689/250000)⟩, ⟨239, true, (67279/200000)⟩, ⟨123, true, (287501/1000000)⟩, ⟨89, true, (108931/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 94, [20, 60, 74], ⟨279, false, (529203/1000000)⟩⟩, ⟨.polynomial 95, [57, 31, 23], ⟨469, true, (451703/1000000)⟩⟩, ⟨.polynomial 52, [77, 31, 76], ⟨189, true, (89339/250000)⟩⟩, ⟨.polynomial 53, [56, 25, 77], ⟨689, true, (216271/500000)⟩⟩, ⟨.polynomial 116, [40, 53], ⟨145, true, (139299/1000000)⟩⟩, ⟨.polynomial 57, [40, 62], ⟨489, true, (126721/1000000)⟩⟩, ⟨.polynomial 111, [3, 65], ⟨149, true, (129513/1000000)⟩⟩, ⟨.polynomial 117, [2], ⟨134, false, (860701/1000000)⟩⟩]
def state55 : List Endpoint := [⟨134, false, (860701/1000000)⟩, ⟨149, true, (129513/1000000)⟩, ⟨489, true, (126721/1000000)⟩, ⟨145, true, (139299/1000000)⟩, ⟨689, true, (216271/500000)⟩, ⟨189, true, (89339/250000)⟩, ⟨469, true, (451703/1000000)⟩, ⟨279, false, (529203/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 97, [32], ⟨135, false, (817133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [61, 96, 56, 105, 49, 99, 63], ⟨368, true, (79051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 42, 102, 106, 49, 54, 45], ⟨146, true, (51321/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 43, 103, 107, 105, 22, 59], ⟨467, true, (5647/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 44, 104, 108, 63, 14, 87], ⟨167, true, (4653/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [80, 3, 105, 108, 58, 21], ⟨56, true, (100157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 4, 106, 109, 82, 45], ⟨356, false, (270053/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [82, 5, 107, 110, 108, 29, 12], ⟨169, true, (162249/1000000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (162249/1000000)⟩, ⟨356, false, (270053/500000)⟩, ⟨56, true, (100157/500000)⟩, ⟨167, true, (4653/25000)⟩, ⟨467, true, (5647/50000)⟩, ⟨146, true, (51321/125000)⟩, ⟨368, true, (79051/500000)⟩, ⟨135, false, (817133/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [82, 46, 28, 110, 56, 101, 53], ⟨378, true, (169659/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [83, 47, 29, 111, 109, 67, 13], ⟨678, true, (150367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [82, 92, 30, 43, 89, 88], ⟨27, false, (115251/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [82, 8, 53, 52, 22, 98, 96], ⟨569, true, (128133/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [82, 18, 106, 53, 117, 59, 113], ⟨16, true, (15871/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [83, 19, 107, 54, 65, 48], ⟨126, true, (3201/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [84, 52, 23, 33, 119, 61, 115], ⟨17, true, (231037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [85, 53, 24, 34, 86, 16], ⟨147, false, (281343/1000000)⟩⟩]
def state57 : List Endpoint := [⟨147, false, (281343/1000000)⟩, ⟨17, true, (231037/1000000)⟩, ⟨126, true, (3201/31250)⟩, ⟨16, true, (15871/125000)⟩, ⟨569, true, (128133/500000)⟩, ⟨27, false, (115251/250000)⟩, ⟨678, true, (150367/1000000)⟩, ⟨378, true, (169659/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [86, 54, 25, 35, 86], ⟨479, false, (307769/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [29, 12, 112, 3, 53, 60, 73], ⟨468, true, (5871/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [25, 48, 112, 113, 37, 69], ⟨246, true, (31417/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [26, 49, 113, 114, 47, 69], ⟨268, true, (174489/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [27, 50, 114, 115, 91, 4, 21], ⟨146, false, (590709/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [28, 51, 115, 116, 91, 4], ⟨469, false, (308387/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [29, 52, 116, 117, 91, 105, 27], ⟨168, false, (57419/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [91, 27, 117, 3, 91], ⟨689, false, (150037/250000)⟩⟩]
def state58 : List Endpoint := [⟨689, false, (150037/250000)⟩, ⟨168, false, (57419/125000)⟩, ⟨469, false, (308387/500000)⟩, ⟨146, false, (590709/1000000)⟩, ⟨268, true, (174489/1000000)⟩, ⟨246, true, (31417/200000)⟩, ⟨468, true, (5871/40000)⟩, ⟨479, false, (307769/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨689, false, (150037/250000)⟩, ⟨168, false, (57419/125000)⟩, ⟨469, false, (308387/500000)⟩, ⟨146, false, (590709/1000000)⟩, ⟨268, true, (174489/1000000)⟩, ⟨246, true, (31417/200000)⟩, ⟨468, true, (5871/40000)⟩, ⟨17, true, (231037/1000000)⟩, ⟨126, true, (3201/31250)⟩, ⟨16, true, (15871/125000)⟩, ⟨569, true, (128133/500000)⟩, ⟨27, false, (115251/250000)⟩, ⟨678, true, (150367/1000000)⟩, ⟨378, true, (169659/1000000)⟩, ⟨169, true, (162249/1000000)⟩, ⟨356, false, (270053/500000)⟩, ⟨56, true, (100157/500000)⟩, ⟨167, true, (4653/25000)⟩, ⟨467, true, (5647/50000)⟩, ⟨146, true, (51321/125000)⟩, ⟨368, true, (79051/500000)⟩, ⟨135, false, (817133/1000000)⟩, ⟨134, false, (860701/1000000)⟩, ⟨489, true, (126721/1000000)⟩, ⟨189, true, (89339/250000)⟩, ⟨278, false, (99179/250000)⟩, ⟨279, true, (377921/1000000)⟩, ⟨239, true, (67279/200000)⟩, ⟨123, true, (287501/1000000)⟩, ⟨89, true, (108931/200000)⟩, ⟨39, true, (412189/1000000)⟩, ⟨28, true, (71869/200000)⟩, ⟨247, true, (181947/1000000)⟩, ⟨578, true, (127871/1000000)⟩, ⟨139, true, (4751/20000)⟩, ⟨29, true, (148441/1000000)⟩, ⟨168, true, (111007/500000)⟩, ⟨157, true, (82977/500000)⟩, ⟨137, true, (212567/1000000)⟩, ⟨234, true, (125217/1000000)⟩, ⟨278, true, (122717/500000)⟩, ⟨679, true, (191921/1000000)⟩, ⟨345, true, (182867/1000000)⟩, ⟨78, true, (186723/1000000)⟩, ⟨46, true, (131837/1000000)⟩, ⟨248, true, (15017/125000)⟩, ⟨179, true, (42839/250000)⟩, ⟨479, true, (147709/1000000)⟩, ⟨148, true, (151289/500000)⟩, ⟨456, true, (334933/1000000)⟩, ⟨356, true, (64183/200000)⟩, ⟨38, true, (171373/500000)⟩, ⟨13, true, (311859/1000000)⟩, ⟨289, true, (747471/1000000)⟩, ⟨35, true, (711643/1000000)⟩, ⟨367, true, (26983/200000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 32, 33, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 61, 62, 67, 68, 70, 72, 73, 74, 77, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [59, 73, 26, 40, 31, 63], ⟨78, false, (338563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 38, 39, 83, 85, 80, 49], ⟨478, true, (29213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 77, 57, 84, 56, 18], ⟨57, true, (39257/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [5, 44, 50, 21, 48, 7, 56], ⟨278, true, (124013/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [61, 78, 37, 41, 58, 56, 55], ⟨37, true, (92207/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 79, 38, 42, 21, 14, 95], ⟨67, true, (3509/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 80, 39, 43, 56, 87, 26], ⟨367, true, (136091/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [63, 80, 53, 81, 35, 96, 34], ⟨237, true, (80747/500000)⟩⟩]
def state59 : List Endpoint := [⟨237, true, (80747/500000)⟩, ⟨367, true, (136091/1000000)⟩, ⟨67, true, (3509/31250)⟩, ⟨37, true, (92207/250000)⟩, ⟨278, true, (124013/500000)⟩, ⟨57, true, (39257/250000)⟩, ⟨478, true, (29213/250000)⟩, ⟨78, false, (338563/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [8, 81, 49, 20, 57, 87, 86], ⟨457, true, (13049/100000)⟩⟩, ⟨.polynomial 60, [3, 84], ⟨35, true, (356069/500000)⟩⟩, ⟨.polynomial 61, [96, 28], ⟨124, true, (71279/100000)⟩⟩, ⟨.polynomial 62, [97, 29], ⟨249, true, (71279/100000)⟩⟩, ⟨.polynomial 63, [98, 24], ⟨289, true, (750217/1000000)⟩⟩, ⟨.polynomial 64, [107, 57, 18], ⟨24, true, (190961/500000)⟩⟩, ⟨.polynomial 65, [108, 8, 100], ⟨27, true, (18643/62500)⟩⟩, ⟨.polynomial 0, [109, 105, 19], ⟨28, true, (360489/1000000)⟩⟩]
def state60 : List Endpoint := [⟨28, true, (360489/1000000)⟩, ⟨27, true, (18643/62500)⟩, ⟨24, true, (190961/500000)⟩, ⟨289, true, (750217/1000000)⟩, ⟨249, true, (71279/100000)⟩, ⟨124, true, (71279/100000)⟩, ⟨35, true, (356069/500000)⟩, ⟨457, true, (13049/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 67, [109, 25, 97], ⟨13, true, (39121/125000)⟩⟩, ⟨.polynomial 68, [110, 107, 37], ⟨38, true, (172051/500000)⟩⟩, ⟨.polynomial 69, [110, 25, 95], ⟨14, true, (417037/1000000)⟩⟩, ⟨.polynomial 98, [16, 62, 52], ⟨58, true, (235811/500000)⟩⟩, ⟨.polynomial 70, [12, 107, 102], ⟨235, true, (173747/500000)⟩⟩, ⟨.polynomial 71, [53, 108, 12], ⟨245, true, (405437/1000000)⟩⟩, ⟨.polynomial 73, [110, 107, 32], ⟨259, true, (221133/500000)⟩⟩, ⟨.polynomial 74, [31, 109, 40], ⟨127, true, (23847/62500)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (23847/62500)⟩, ⟨259, true, (221133/500000)⟩, ⟨245, true, (405437/1000000)⟩, ⟨235, true, (173747/500000)⟩, ⟨58, true, (235811/500000)⟩, ⟨14, true, (417037/1000000)⟩, ⟨38, true, (172051/500000)⟩, ⟨13, true, (39121/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 75, [32, 28, 60], ⟨128, true, (99787/200000)⟩⟩, ⟨.polynomial 77, [84, 21, 98], ⟨279, false, (526611/1000000)⟩⟩, ⟨.polynomial 78, [108, 19, 101], ⟨356, true, (322091/1000000)⟩⟩, ⟨.polynomial 79, [40, 107, 100], ⟨389, true, (355659/1000000)⟩⟩, ⟨.polynomial 80, [19, 46, 103], ⟨456, true, (33643/100000)⟩⟩, ⟨.polynomial 81, [106, 27, 103], ⟨148, true, (75713/250000)⟩⟩, ⟨.polynomial 112, [42, 71, 103], ⟨689, true, (54411/125000)⟩⟩, ⟨.polynomial 1, [21, 121, 124, 11, 97], ⟨56, true, (200473/1000000)⟩⟩]
def state62 : List Endpoint := [⟨56, true, (200473/1000000)⟩, ⟨689, true, (54411/125000)⟩, ⟨148, true, (75713/250000)⟩, ⟨456, true, (33643/100000)⟩, ⟨389, true, (355659/1000000)⟩, ⟨356, true, (322091/1000000)⟩, ⟨279, false, (526611/1000000)⟩, ⟨128, true, (99787/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨56, true, (200473/1000000)⟩, ⟨689, true, (54411/125000)⟩, ⟨148, true, (75713/250000)⟩, ⟨456, true, (33643/100000)⟩, ⟨389, true, (355659/1000000)⟩, ⟨356, true, (322091/1000000)⟩, ⟨279, false, (526611/1000000)⟩, ⟨128, true, (99787/200000)⟩, ⟨127, true, (23847/62500)⟩, ⟨259, true, (221133/500000)⟩, ⟨245, true, (405437/1000000)⟩, ⟨235, true, (173747/500000)⟩, ⟨58, true, (235811/500000)⟩, ⟨14, true, (417037/1000000)⟩, ⟨38, true, (172051/500000)⟩, ⟨13, true, (39121/125000)⟩, ⟨28, true, (360489/1000000)⟩, ⟨27, true, (18643/62500)⟩, ⟨24, true, (190961/500000)⟩, ⟨289, true, (750217/1000000)⟩, ⟨249, true, (71279/100000)⟩, ⟨124, true, (71279/100000)⟩, ⟨35, true, (356069/500000)⟩, ⟨367, true, (136091/1000000)⟩, ⟨67, true, (3509/31250)⟩, ⟨37, true, (92207/250000)⟩, ⟨278, true, (124013/500000)⟩, ⟨478, true, (29213/250000)⟩, ⟨78, false, (338563/1000000)⟩, ⟨689, false, (150037/250000)⟩, ⟨168, false, (57419/125000)⟩, ⟨469, false, (308387/500000)⟩, ⟨146, false, (590709/1000000)⟩, ⟨468, true, (5871/40000)⟩, ⟨17, true, (231037/1000000)⟩, ⟨16, true, (15871/125000)⟩, ⟨27, false, (115251/250000)⟩, ⟨678, true, (150367/1000000)⟩, ⟨378, true, (169659/1000000)⟩, ⟨169, true, (162249/1000000)⟩, ⟨356, false, (270053/500000)⟩, ⟨167, true, (4653/25000)⟩, ⟨467, true, (5647/50000)⟩, ⟨146, true, (51321/125000)⟩, ⟨134, false, (860701/1000000)⟩, ⟨489, true, (126721/1000000)⟩, ⟨189, true, (89339/250000)⟩, ⟨278, false, (99179/250000)⟩, ⟨279, true, (377921/1000000)⟩, ⟨89, true, (108931/200000)⟩, ⟨39, true, (412189/1000000)⟩, ⟨247, true, (181947/1000000)⟩, ⟨139, true, (4751/20000)⟩, ⟨29, true, (148441/1000000)⟩, ⟨234, true, (125217/1000000)⟩, ⟨345, true, (182867/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38, 39, 41, 43, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 57, 58, 61, 62, 64, 66, 67, 71, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 84, [51, 85, 20, 86, 6], ⟨246, true, (158011/1000000)⟩⟩, ⟨.polynomial 85, [87, 20, 86, 27, 7], ⟨268, true, (17629/100000)⟩⟩, ⟨.polynomial 6, [24, 86, 16, 57, 70], ⟨358, true, (80317/500000)⟩⟩, ⟨.polynomial 9, [57, 5, 24, 87, 47], ⟨248, true, (121077/1000000)⟩⟩, ⟨.polynomial 11, [26, 79, 4, 86, 44], ⟨57, true, (157141/1000000)⟩⟩, ⟨.polynomial 118, [4, 44, 90, 48, 36], ⟨126, true, (103473/1000000)⟩⟩, ⟨.polynomial 99, [57, 79, 54, 33, 53], ⟨479, true, (9623/62500)⟩⟩, ⟨.polynomial 100, [15, 80, 55, 81, 54], ⟨179, true, (178039/1000000)⟩⟩]
def state63 : List Endpoint := [⟨179, true, (178039/1000000)⟩, ⟨479, true, (9623/62500)⟩, ⟨126, true, (103473/1000000)⟩, ⟨57, true, (157141/1000000)⟩, ⟨248, true, (121077/1000000)⟩, ⟨358, true, (80317/500000)⟩, ⟨268, true, (17629/100000)⟩, ⟨246, true, (158011/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 18, [61, 54, 99, 27, 71], ⟨129, true, (37231/250000)⟩⟩, ⟨.polynomial 24, [30, 99, 11, 103, 5, 44, 69], ⟨46, true, (132269/1000000)⟩⟩, ⟨.polynomial 101, [56, 104, 29, 45, 1, 100, 70], ⟨69, true, (85711/500000)⟩⟩, ⟨.polynomial 25, [13, 28, 18, 103, 7, 45, 73], ⟨78, true, (47347/250000)⟩⟩, ⟨.polynomial 102, [91, 37, 9, 104, 96, 7, 40], ⟨345, true, (188603/1000000)⟩⟩, ⟨.polynomial 119, [24, 1, 95, 29, 100, 27, 77], ⟨237, true, (162433/1000000)⟩⟩, ⟨.polynomial 27, [102, 63, 99, 26, 23, 104, 84], ⟨569, true, (8077/31250)⟩⟩, ⟨.polynomial 28, [101, 64, 63, 105, 100, 3, 85], ⟨679, true, (24631/125000)⟩⟩]
def state64 : List Endpoint := [⟨679, true, (24631/125000)⟩, ⟨569, true, (8077/31250)⟩, ⟨237, true, (162433/1000000)⟩, ⟨345, true, (188603/1000000)⟩, ⟨78, true, (47347/250000)⟩, ⟨69, true, (85711/500000)⟩, ⟨46, true, (132269/1000000)⟩, ⟨129, true, (37231/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 120, [97, 35, 55, 105, 68, 14, 76], ⟨369, true, (152633/1000000)⟩⟩, ⟨.polynomial 109, [90, 16, 36, 59, 65, 50, 48], ⟨278, true, (50227/200000)⟩⟩, ⟨.polynomial 113, [102, 12, 14, 99, 107, 61, 48], ⟨234, true, (25717/200000)⟩⟩, ⟨.polynomial 110, [33, 11, 23, 53, 69, 93, 82], ⟨137, true, (110203/500000)⟩⟩, ⟨.polynomial 103, [30, 12, 98, 28, 29, 97, 81], ⟨157, true, (85749/500000)⟩⟩, ⟨.polynomial 88, [42, 111, 34, 19, 116, 54, 93], ⟨168, true, (112929/500000)⟩⟩, ⟨.polynomial 114, [117, 23, 13, 112, 113, 20, 52], ⟨29, true, (15397/100000)⟩⟩, ⟨.polynomial 115, [38, 96, 114, 61, 73, 97, 51], ⟨139, true, (245797/1000000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (245797/1000000)⟩, ⟨29, true, (15397/100000)⟩, ⟨168, true, (112929/500000)⟩, ⟨157, true, (85749/500000)⟩, ⟨137, true, (110203/500000)⟩, ⟨234, true, (25717/200000)⟩, ⟨278, true, (50227/200000)⟩, ⟨369, true, (152633/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 89, [34, 97, 102, 6, 33, 51, 85], ⟨578, true, (6497/50000)⟩⟩, ⟨.polynomial 90, [43, 17, 38, 73, 120, 18, 87], ⟨79, true, (275867/1000000)⟩⟩, ⟨.polynomial 104, [25, 99, 68, 45, 112, 71, 55], ⟨247, true, (185303/1000000)⟩⟩, ⟨.polynomial 39, [121, 117, 25], ⟨28, true, (36229/100000)⟩⟩, ⟨.polynomial 105, [121, 17, 11], ⟨39, true, (83411/200000)⟩⟩, ⟨.polynomial 121, [121, 3, 22], ⟨49, true, (104567/200000)⟩⟩, ⟨.polynomial 43, [25, 18, 5], ⟨58, true, (476469/1000000)⟩⟩, ⟨.polynomial 91, [19, 5, 104], ⟨89, true, (111651/200000)⟩⟩]
def state66 : List Endpoint := [⟨89, true, (111651/200000)⟩, ⟨58, true, (476469/1000000)⟩, ⟨49, true, (104567/200000)⟩, ⟨39, true, (83411/200000)⟩, ⟨28, true, (36229/100000)⟩, ⟨247, true, (185303/1000000)⟩, ⟨79, true, (275867/1000000)⟩, ⟨578, true, (6497/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨89, true, (111651/200000)⟩, ⟨58, true, (476469/1000000)⟩, ⟨49, true, (104567/200000)⟩, ⟨39, true, (83411/200000)⟩, ⟨28, true, (36229/100000)⟩, ⟨247, true, (185303/1000000)⟩, ⟨79, true, (275867/1000000)⟩, ⟨578, true, (6497/50000)⟩, ⟨139, true, (245797/1000000)⟩, ⟨29, true, (15397/100000)⟩, ⟨168, true, (112929/500000)⟩, ⟨157, true, (85749/500000)⟩, ⟨137, true, (110203/500000)⟩, ⟨234, true, (25717/200000)⟩, ⟨278, true, (50227/200000)⟩, ⟨679, true, (24631/125000)⟩, ⟨569, true, (8077/31250)⟩, ⟨237, true, (162433/1000000)⟩, ⟨345, true, (188603/1000000)⟩, ⟨78, true, (47347/250000)⟩, ⟨46, true, (132269/1000000)⟩, ⟨129, true, (37231/250000)⟩, ⟨179, true, (178039/1000000)⟩, ⟨479, true, (9623/62500)⟩, ⟨126, true, (103473/1000000)⟩, ⟨248, true, (121077/1000000)⟩, ⟨358, true, (80317/500000)⟩, ⟨268, true, (17629/100000)⟩, ⟨246, true, (158011/1000000)⟩, ⟨148, true, (75713/250000)⟩, ⟨456, true, (33643/100000)⟩, ⟨389, true, (355659/1000000)⟩, ⟨356, true, (322091/1000000)⟩, ⟨14, true, (417037/1000000)⟩, ⟨38, true, (172051/500000)⟩, ⟨13, true, (39121/125000)⟩, ⟨289, true, (750217/1000000)⟩, ⟨124, true, (71279/100000)⟩, ⟨35, true, (356069/500000)⟩, ⟨367, true, (136091/1000000)⟩, ⟨67, true, (3509/31250)⟩, ⟨478, true, (29213/250000)⟩, ⟨146, false, (590709/1000000)⟩, ⟨468, true, (5871/40000)⟩, ⟨17, true, (231037/1000000)⟩, ⟨27, false, (115251/250000)⟩, ⟨678, true, (150367/1000000)⟩, ⟨378, true, (169659/1000000)⟩, ⟨167, true, (4653/25000)⟩, ⟨467, true, (5647/50000)⟩, ⟨279, true, (377921/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨148, false, (652243783731/1000000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 34, 35, 36, 37, 45, 46, 47, 51, 53, 54, 55, 56, 59, 64, 65, 66, 68, 69, 70, 73, 74, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 122, [17, 82, 77], ⟨235, true, (348433/1000000)⟩⟩, ⟨.polynomial 93, [58, 6, 73], ⟨127, false, (2957/5000)⟩⟩, ⟨.polynomial 46, [7, 52, 25], ⟨249, true, (89649/125000)⟩⟩, ⟨.polynomial 47, [86, 83, 19], ⟨259, true, (27779/62500)⟩⟩, ⟨.polynomial 48, [28, 85, 52], ⟨127, true, (382593/1000000)⟩⟩, ⟨.polynomial 49, [86, 85, 20], ⟨279, true, (47881/125000)⟩⟩, ⟨.polynomial 94, [0, 60, 74], ⟨278, false, (391589/1000000)⟩⟩, ⟨.polynomial 94, [21, 61, 75], ⟨279, false, (261751/500000)⟩⟩]
def state67 : List Endpoint := [⟨279, false, (261751/500000)⟩, ⟨278, false, (391589/1000000)⟩, ⟨279, true, (47881/125000)⟩, ⟨127, true, (382593/1000000)⟩, ⟨259, true, (27779/62500)⟩, ⟨249, true, (89649/125000)⟩, ⟨127, false, (2957/5000)⟩, ⟨235, true, (348433/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 95, [57, 31, 23], ⟨469, true, (115989/250000)⟩⟩, ⟨.polynomial 52, [78, 31, 77], ⟨189, true, (364039/1000000)⟩⟩, ⟨.polynomial 53, [56, 25, 78], ⟨689, true, (88083/200000)⟩⟩, ⟨.polynomial 116, [41, 53], ⟨145, true, (28433/200000)⟩⟩, ⟨.polynomial 57, [41, 63], ⟨489, true, (31709/250000)⟩⟩, ⟨.polynomial 111, [3, 66], ⟨149, true, (26387/200000)⟩⟩, ⟨.polynomial 117, [2], ⟨134, false, (171567/200000)⟩⟩, ⟨.polynomial 97, [33], ⟨135, false, (811397/1000000)⟩⟩]
def state68 : List Endpoint := [⟨135, false, (811397/1000000)⟩, ⟨134, false, (171567/200000)⟩, ⟨149, true, (26387/200000)⟩, ⟨489, true, (31709/250000)⟩, ⟨145, true, (28433/200000)⟩, ⟨689, true, (88083/200000)⟩, ⟨189, true, (364039/1000000)⟩, ⟨469, true, (115989/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [61, 97, 56, 105, 50, 100, 63], ⟨368, true, (1989/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 44, 102, 106, 50, 54, 46], ⟨146, true, (103463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 45, 103, 107, 105, 23, 59], ⟨467, true, (113583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 46, 104, 108, 63, 14, 88], ⟨167, true, (95343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 3, 105, 108, 58, 21], ⟨56, true, (100647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 4, 106, 109, 83, 47], ⟨356, false, (134867/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [83, 5, 107, 110, 108, 30, 12], ⟨169, true, (164777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [83, 46, 29, 110, 57, 102, 54], ⟨378, true, (172311/1000000)⟩⟩]
def state69 : List Endpoint := [⟨378, true, (172311/1000000)⟩, ⟨169, true, (164777/1000000)⟩, ⟨356, false, (134867/250000)⟩, ⟨56, true, (100647/500000)⟩, ⟨167, true, (95343/500000)⟩, ⟨467, true, (113583/1000000)⟩, ⟨146, true, (103463/250000)⟩, ⟨368, true, (1989/12500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [84, 47, 30, 111, 109, 67, 13], ⟨678, true, (76133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [83, 93, 31, 44, 90, 89], ⟨27, false, (230469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [83, 8, 50, 54, 22, 99, 97], ⟨569, true, (52049/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [83, 18, 107, 55, 117, 60, 113], ⟨16, true, (31933/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [84, 19, 108, 56, 65, 49], ⟨126, true, (103523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [85, 52, 23, 34, 119, 62, 115], ⟨17, true, (236057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [86, 53, 24, 35, 87, 16], ⟨147, false, (271821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [87, 54, 25, 36, 87], ⟨479, false, (149643/500000)⟩⟩]
def state70 : List Endpoint := [⟨479, false, (149643/500000)⟩, ⟨147, false, (271821/1000000)⟩, ⟨17, true, (236057/1000000)⟩, ⟨126, true, (103523/1000000)⟩, ⟨16, true, (31933/250000)⟩, ⟨569, true, (52049/200000)⟩, ⟨27, false, (230469/500000)⟩, ⟨678, true, (76133/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [30, 12, 113, 3, 57, 61, 73], ⟨468, true, (147463/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [25, 48, 113, 114, 38, 30], ⟨246, true, (20041/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [26, 49, 114, 115, 48, 70], ⟨268, true, (177889/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [27, 50, 115, 116, 92, 4, 21], ⟨146, false, (585549/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [28, 51, 116, 117, 92, 4], ⟨469, false, (122507/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [29, 52, 117, 118, 92, 106, 27], ⟨168, false, (113531/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [92, 27, 118, 3, 92], ⟨689, false, (149187/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [93, 107, 33, 53, 43, 97], ⟨78, false, (166687/500000)⟩⟩]
def state71 : List Endpoint := [⟨78, false, (166687/500000)⟩, ⟨689, false, (149187/250000)⟩, ⟨168, false, (113531/250000)⟩, ⟨469, false, (122507/200000)⟩, ⟨146, false, (585549/1000000)⟩, ⟨268, true, (177889/1000000)⟩, ⟨246, true, (20041/125000)⟩, ⟨468, true, (147463/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨78, false, (166687/500000)⟩, ⟨689, false, (149187/250000)⟩, ⟨168, false, (113531/250000)⟩, ⟨469, false, (122507/200000)⟩, ⟨146, false, (585549/1000000)⟩, ⟨268, true, (177889/1000000)⟩, ⟨246, true, (20041/125000)⟩, ⟨468, true, (147463/1000000)⟩, ⟨17, true, (236057/1000000)⟩, ⟨126, true, (103523/1000000)⟩, ⟨16, true, (31933/250000)⟩, ⟨569, true, (52049/200000)⟩, ⟨27, false, (230469/500000)⟩, ⟨678, true, (76133/500000)⟩, ⟨378, true, (172311/1000000)⟩, ⟨169, true, (164777/1000000)⟩, ⟨356, false, (134867/250000)⟩, ⟨56, true, (100647/500000)⟩, ⟨167, true, (95343/500000)⟩, ⟨467, true, (113583/1000000)⟩, ⟨146, true, (103463/250000)⟩, ⟨368, true, (1989/12500)⟩, ⟨135, false, (811397/1000000)⟩, ⟨134, false, (171567/200000)⟩, ⟨489, true, (31709/250000)⟩, ⟨189, true, (364039/1000000)⟩, ⟨278, false, (391589/1000000)⟩, ⟨279, true, (47881/125000)⟩, ⟨235, true, (348433/1000000)⟩, ⟨89, true, (111651/200000)⟩, ⟨49, true, (104567/200000)⟩, ⟨39, true, (83411/200000)⟩, ⟨247, true, (185303/1000000)⟩, ⟨578, true, (6497/50000)⟩, ⟨139, true, (245797/1000000)⟩, ⟨29, true, (15397/100000)⟩, ⟨168, true, (112929/500000)⟩, ⟨157, true, (85749/500000)⟩, ⟨137, true, (110203/500000)⟩, ⟨234, true, (25717/200000)⟩, ⟨679, true, (24631/125000)⟩, ⟨345, true, (188603/1000000)⟩, ⟨78, true, (47347/250000)⟩, ⟨46, true, (132269/1000000)⟩, ⟨479, true, (9623/62500)⟩, ⟨248, true, (121077/1000000)⟩, ⟨148, true, (75713/250000)⟩, ⟨456, true, (33643/100000)⟩, ⟨356, true, (322091/1000000)⟩, ⟨38, true, (172051/500000)⟩, ⟨13, true, (39121/125000)⟩, ⟨289, true, (750217/1000000)⟩, ⟨35, true, (356069/500000)⟩, ⟨367, true, (136091/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 33, 34, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 55, 58, 59, 60, 63, 65, 69, 70, 72, 74, 75, 76, 78, 79, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 37, 38, 79, 81, 76, 46], ⟨478, true, (29263/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 73, 54, 80, 53, 18], ⟨57, true, (39367/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [5, 42, 46, 21, 47, 7, 53], ⟨278, true, (252019/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [58, 74, 36, 40, 55, 53, 52], ⟨37, true, (92537/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 75, 37, 41, 21, 14, 91], ⟨67, true, (112639/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 76, 38, 42, 53, 83, 26], ⟨367, true, (428/3125)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [7, 76, 46, 19, 53, 82, 81], ⟨457, true, (130937/1000000)⟩⟩, ⟨.polynomial 60, [2, 79], ⟨35, true, (712489/1000000)⟩⟩]
def state72 : List Endpoint := [⟨35, true, (712489/1000000)⟩, ⟨457, true, (130937/1000000)⟩, ⟨367, true, (428/3125)⟩, ⟨67, true, (112639/1000000)⟩, ⟨37, true, (92537/250000)⟩, ⟨278, true, (252019/1000000)⟩, ⟨57, true, (39367/250000)⟩, ⟨478, true, (29263/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 61, [91, 27], ⟨124, true, (713433/1000000)⟩⟩, ⟨.polynomial 63, [92, 22], ⟨289, true, (188029/250000)⟩⟩, ⟨.polynomial 64, [101, 53, 16], ⟨24, true, (385597/1000000)⟩⟩, ⟨.polynomial 123, [102, 28, 96], ⟨25, true, (193647/500000)⟩⟩, ⟨.polynomial 65, [103, 7, 95], ⟨27, true, (298639/1000000)⟩⟩, ⟨.polynomial 0, [104, 100, 18], ⟨28, true, (363889/1000000)⟩⟩, ⟨.polynomial 67, [104, 24, 92], ⟨13, true, (78433/250000)⟩⟩, ⟨.polynomial 68, [105, 102, 36], ⟨38, true, (2157/6250)⟩⟩]
def state73 : List Endpoint := [⟨38, true, (2157/6250)⟩, ⟨13, true, (78433/250000)⟩, ⟨28, true, (363889/1000000)⟩, ⟨27, true, (298639/1000000)⟩, ⟨25, true, (193647/500000)⟩, ⟨24, true, (385597/1000000)⟩, ⟨289, true, (188029/250000)⟩, ⟨124, true, (713433/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 69, [105, 24, 90], ⟨14, true, (422057/1000000)⟩⟩, ⟨.polynomial 98, [15, 59, 50], ⟨58, true, (119199/250000)⟩⟩, ⟨.polynomial 71, [50, 102, 11], ⟨245, true, (10231/25000)⟩⟩, ⟨.polynomial 124, [51, 46, 63], ⟨249, true, (722319/1000000)⟩⟩, ⟨.polynomial 73, [105, 102, 31], ⟨259, true, (89249/200000)⟩⟩, ⟨.polynomial 74, [30, 104, 39], ⟨127, true, (387209/1000000)⟩⟩, ⟨.polynomial 75, [31, 27, 58], ⟨128, true, (50727/100000)⟩⟩, ⟨.polynomial 77, [79, 20, 93], ⟨279, false, (261309/500000)⟩⟩]
def state74 : List Endpoint := [⟨279, false, (261309/500000)⟩, ⟨128, true, (50727/100000)⟩, ⟨127, true, (387209/1000000)⟩, ⟨259, true, (89249/200000)⟩, ⟨249, true, (722319/1000000)⟩, ⟨245, true, (10231/25000)⟩, ⟨58, true, (119199/250000)⟩, ⟨14, true, (422057/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 78, [103, 18, 96], ⟨356, true, (4037/12500)⟩⟩, ⟨.polynomial 79, [39, 102, 95], ⟨389, true, (358311/1000000)⟩⟩, ⟨.polynomial 80, [19, 45, 98], ⟨456, true, (4219/12500)⟩⟩, ⟨.polynomial 81, [101, 26, 98], ⟨148, true, (75763/250000)⟩⟩, ⟨.polynomial 112, [41, 68, 98], ⟨689, true, (221157/500000)⟩⟩, ⟨.polynomial 1, [21, 116, 119, 11, 92], ⟨56, true, (201409/1000000)⟩⟩, ⟨.polynomial 84, [62, 112, 10, 113, 6], ⟨246, true, (161511/1000000)⟩⟩, ⟨.polynomial 85, [114, 21, 113, 28, 7], ⟨268, true, (89343/500000)⟩⟩]
def state75 : List Endpoint := [⟨268, true, (89343/500000)⟩, ⟨246, true, (161511/1000000)⟩, ⟨56, true, (201409/1000000)⟩, ⟨689, true, (221157/500000)⟩, ⟨148, true, (75763/250000)⟩, ⟨456, true, (4219/12500)⟩, ⟨389, true, (358311/1000000)⟩, ⟨356, true, (4037/12500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 6, [24, 113, 16, 73, 97], ⟨358, true, (163369/1000000)⟩⟩, ⟨.polynomial 7, [18, 0, 17, 113, 97], ⟨138, true, (286157/1000000)⟩⟩, ⟨.polynomial 9, [73, 6, 25, 115, 57], ⟨248, true, (12277/100000)⟩⟩, ⟨.polynomial 11, [27, 107, 5, 114, 51], ⟨57, true, (39387/250000)⟩⟩, ⟨.polynomial 118, [5, 51, 118, 56, 39], ⟨126, true, (53141/500000)⟩⟩, ⟨.polynomial 99, [69, 107, 64, 36, 63], ⟨479, true, (158507/1000000)⟩⟩, ⟨.polynomial 100, [16, 108, 65, 109, 64], ⟨179, true, (182931/1000000)⟩⟩, ⟨.polynomial 18, [74, 64, 127, 29, 99], ⟨129, true, (152781/1000000)⟩⟩]
def state76 : List Endpoint := [⟨129, true, (152781/1000000)⟩, ⟨179, true, (182931/1000000)⟩, ⟨479, true, (158507/1000000)⟩, ⟨126, true, (53141/500000)⟩, ⟨57, true, (39387/250000)⟩, ⟨248, true, (12277/100000)⟩, ⟨138, true, (286157/1000000)⟩, ⟨358, true, (163369/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨129, true, (152781/1000000)⟩, ⟨179, true, (182931/1000000)⟩, ⟨479, true, (158507/1000000)⟩, ⟨126, true, (53141/500000)⟩, ⟨57, true, (39387/250000)⟩, ⟨248, true, (12277/100000)⟩, ⟨138, true, (286157/1000000)⟩, ⟨358, true, (163369/1000000)⟩, ⟨268, true, (89343/500000)⟩, ⟨246, true, (161511/1000000)⟩, ⟨689, true, (221157/500000)⟩, ⟨148, true, (75763/250000)⟩, ⟨456, true, (4219/12500)⟩, ⟨389, true, (358311/1000000)⟩, ⟨356, true, (4037/12500)⟩, ⟨128, true, (50727/100000)⟩, ⟨127, true, (387209/1000000)⟩, ⟨259, true, (89249/200000)⟩, ⟨245, true, (10231/25000)⟩, ⟨58, true, (119199/250000)⟩, ⟨14, true, (422057/1000000)⟩, ⟨38, true, (2157/6250)⟩, ⟨13, true, (78433/250000)⟩, ⟨28, true, (363889/1000000)⟩, ⟨27, true, (298639/1000000)⟩, ⟨25, true, (193647/500000)⟩, ⟨24, true, (385597/1000000)⟩, ⟨289, true, (188029/250000)⟩, ⟨124, true, (713433/1000000)⟩, ⟨35, true, (712489/1000000)⟩, ⟨67, true, (112639/1000000)⟩, ⟨37, true, (92537/250000)⟩, ⟨478, true, (29263/250000)⟩, ⟨78, false, (166687/500000)⟩, ⟨689, false, (149187/250000)⟩, ⟨168, false, (113531/250000)⟩, ⟨469, false, (122507/200000)⟩, ⟨146, false, (585549/1000000)⟩, ⟨468, true, (147463/1000000)⟩, ⟨17, true, (236057/1000000)⟩, ⟨16, true, (31933/250000)⟩, ⟨27, false, (230469/500000)⟩, ⟨678, true, (76133/500000)⟩, ⟨378, true, (172311/1000000)⟩, ⟨169, true, (164777/1000000)⟩, ⟨167, true, (95343/500000)⟩, ⟨467, true, (113583/1000000)⟩, ⟨146, true, (103463/250000)⟩, ⟨134, false, (171567/200000)⟩, ⟨489, true, (31709/250000)⟩, ⟨189, true, (364039/1000000)⟩, ⟨279, true, (47881/125000)⟩, ⟨235, true, (348433/1000000)⟩, ⟨89, true, (111651/200000)⟩, ⟨49, true, (104567/200000)⟩, ⟨39, true, (83411/200000)⟩, ⟨139, true, (245797/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 39, 40, 41, 42, 43, 44, 47, 48, 50, 52, 53, 54, 55, 58, 59, 60, 63, 64, 65, 67, 68, 69, 70, 71, 74, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 24, [28, 90, 11, 94, 5, 40, 60], ⟨46, true, (26547/200000)⟩⟩, ⟨.polynomial 101, [51, 95, 28, 41, 1, 91, 61], ⟨69, true, (10849/62500)⟩⟩, ⟨.polynomial 25, [13, 26, 17, 94, 7, 41, 64], ⟨78, true, (47907/250000)⟩⟩, ⟨.polynomial 102, [82, 34, 10, 95, 87, 7, 36], ⟨345, true, (192783/1000000)⟩⟩, ⟨.polynomial 125, [52, 37, 10, 96, 88, 43, 35], ⟨148, false, (641403/1000000)⟩⟩, ⟨.polynomial 119, [57, 2, 87, 28, 92, 26, 69], ⟨237, true, (82063/500000)⟩⟩, ⟨.polynomial 27, [94, 59, 91, 25, 23, 96, 76], ⟨569, true, (8203/31250)⟩⟩, ⟨.polynomial 28, [93, 60, 58, 97, 92, 4, 77], ⟨679, true, (200763/1000000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (200763/1000000)⟩, ⟨569, true, (8203/31250)⟩, ⟨237, true, (82063/500000)⟩, ⟨148, false, (641403/1000000)⟩, ⟨345, true, (192783/1000000)⟩, ⟨78, true, (47907/250000)⟩, ⟨69, true, (10849/62500)⟩, ⟨46, true, (26547/200000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 120, [89, 35, 52, 97, 64, 16, 68], ⟨369, true, (155589/1000000)⟩⟩, ⟨.polynomial 109, [82, 18, 36, 55, 60, 47, 45], ⟨278, true, (256203/1000000)⟩⟩, ⟨.polynomial 126, [35, 12, 97, 64, 34, 88, 71], ⟨57, true, (31761/200000)⟩⟩, ⟨.polynomial 113, [95, 14, 16, 92, 100, 58, 46], ⟨234, true, (6583/50000)⟩⟩, ⟨.polynomial 110, [33, 13, 25, 51, 67, 86, 75], ⟨137, true, (113073/500000)⟩⟩, ⟨.polynomial 103, [31, 14, 91, 29, 30, 90, 74], ⟨157, true, (175619/1000000)⟩⟩, ⟨.polynomial 88, [42, 104, 34, 22, 109, 52, 86], ⟨168, true, (228831/1000000)⟩⟩, ⟨.polynomial 114, [110, 25, 15, 105, 106, 23, 50], ⟨29, true, (79231/500000)⟩⟩]
def state78 : List Endpoint := [⟨29, true, (79231/500000)⟩, ⟨168, true, (228831/1000000)⟩, ⟨157, true, (175619/1000000)⟩, ⟨137, true, (113073/500000)⟩, ⟨234, true, (6583/50000)⟩, ⟨57, true, (31761/200000)⟩, ⟨278, true, (256203/1000000)⟩, ⟨369, true, (155589/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 115, [38, 89, 107, 59, 71, 90, 49], ⟨139, true, (251933/1000000)⟩⟩, ⟨.polynomial 89, [35, 90, 95, 7, 34, 49, 78], ⟨578, true, (131529/1000000)⟩⟩, ⟨.polynomial 90, [44, 19, 38, 69, 113, 20, 80], ⟨79, true, (283943/1000000)⟩⟩, ⟨.polynomial 104, [28, 92, 65, 46, 105, 68, 53], ⟨247, true, (47023/250000)⟩⟩, ⟨.polynomial 39, [114, 110, 28], ⟨28, true, (182343/500000)⟩⟩, ⟨.polynomial 105, [114, 19, 12], ⟨39, true, (422173/1000000)⟩⟩, ⟨.polynomial 121, [114, 3, 24], ⟨49, true, (10709/20000)⟩⟩, ⟨.polynomial 43, [12, 20, 5], ⟨58, true, (240981/500000)⟩⟩]
def state79 : List Endpoint := [⟨58, true, (240981/500000)⟩, ⟨49, true, (10709/20000)⟩, ⟨39, true, (422173/1000000)⟩, ⟨28, true, (182343/500000)⟩, ⟨247, true, (47023/250000)⟩, ⟨79, true, (283943/1000000)⟩, ⟨578, true, (131529/1000000)⟩, ⟨139, true, (251933/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨58, true, (240981/500000)⟩, ⟨49, true, (10709/20000)⟩, ⟨39, true, (422173/1000000)⟩, ⟨28, true, (182343/500000)⟩, ⟨247, true, (47023/250000)⟩, ⟨79, true, (283943/1000000)⟩, ⟨578, true, (131529/1000000)⟩, ⟨139, true, (251933/1000000)⟩, ⟨29, true, (79231/500000)⟩, ⟨168, true, (228831/1000000)⟩, ⟨157, true, (175619/1000000)⟩, ⟨137, true, (113073/500000)⟩, ⟨234, true, (6583/50000)⟩, ⟨57, true, (31761/200000)⟩, ⟨278, true, (256203/1000000)⟩, ⟨679, true, (200763/1000000)⟩, ⟨569, true, (8203/31250)⟩, ⟨237, true, (82063/500000)⟩, ⟨148, false, (641403/1000000)⟩, ⟨345, true, (192783/1000000)⟩, ⟨78, true, (47907/250000)⟩, ⟨46, true, (26547/200000)⟩, ⟨179, true, (182931/1000000)⟩, ⟨479, true, (158507/1000000)⟩, ⟨126, true, (53141/500000)⟩, ⟨248, true, (12277/100000)⟩, ⟨268, true, (89343/500000)⟩, ⟨246, true, (161511/1000000)⟩, ⟨148, true, (75763/250000)⟩, ⟨456, true, (4219/12500)⟩, ⟨389, true, (358311/1000000)⟩, ⟨356, true, (4037/12500)⟩, ⟨14, true, (422057/1000000)⟩, ⟨38, true, (2157/6250)⟩, ⟨13, true, (78433/250000)⟩, ⟨289, true, (188029/250000)⟩, ⟨124, true, (713433/1000000)⟩, ⟨35, true, (712489/1000000)⟩, ⟨67, true, (112639/1000000)⟩, ⟨478, true, (29263/250000)⟩, ⟨146, false, (585549/1000000)⟩, ⟨468, true, (147463/1000000)⟩, ⟨17, true, (236057/1000000)⟩, ⟨27, false, (230469/500000)⟩, ⟨678, true, (76133/500000)⟩, ⟨378, true, (172311/1000000)⟩, ⟨167, true, (95343/500000)⟩, ⟨467, true, (113583/1000000)⟩, ⟨279, true, (47881/125000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨29, false, (126098104643/250000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 32, 33, 35, 36, 37, 38, 44, 45, 46, 51, 52, 53, 54, 56, 61, 62, 63, 65, 66, 67, 69, 70, 75, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 91, [20, 5, 65], ⟨89, true, (568571/1000000)⟩⟩, ⟨.polynomial 122, [18, 80, 75], ⟨235, true, (175063/500000)⟩⟩, ⟨.polynomial 93, [56, 6, 71], ⟨127, false, (588611/1000000)⟩⟩, ⟨.polynomial 46, [7, 51, 26], ⟨249, true, (729647/1000000)⟩⟩, ⟨.polynomial 47, [84, 81, 20], ⟨259, true, (28031/62500)⟩⟩, ⟨.polynomial 127, [84, 19, 11], ⟨258, true, (120183/250000)⟩⟩, ⟨.polynomial 48, [30, 84, 52], ⟨127, true, (24373/62500)⟩⟩, ⟨.polynomial 49, [85, 84, 22], ⟨279, true, (386763/1000000)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (386763/1000000)⟩, ⟨127, true, (24373/62500)⟩, ⟨258, true, (120183/250000)⟩, ⟨259, true, (28031/62500)⟩, ⟨249, true, (729647/1000000)⟩, ⟨127, false, (588611/1000000)⟩, ⟨235, true, (175063/500000)⟩, ⟨89, true, (568571/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 94, [0, 59, 73], ⟨278, false, (193937/500000)⟩⟩, ⟨.polynomial 94, [23, 60, 74], ⟨279, false, (259217/500000)⟩⟩, ⟨.polynomial 95, [57, 33, 25], ⟨469, true, (472853/1000000)⟩⟩, ⟨.polynomial 52, [77, 33, 76], ⟨189, true, (368931/1000000)⟩⟩, ⟨.polynomial 53, [56, 27, 77], ⟨689, true, (446029/1000000)⟩⟩, ⟨.polynomial 116, [42, 53], ⟨145, true, (18041/125000)⟩⟩, ⟨.polynomial 57, [42, 63], ⟨489, true, (126919/1000000)⟩⟩, ⟨.polynomial 111, [3, 33], ⟨149, true, (137617/1000000)⟩⟩]
def state81 : List Endpoint := [⟨149, true, (137617/1000000)⟩, ⟨489, true, (126919/1000000)⟩, ⟨145, true, (18041/125000)⟩, ⟨689, true, (446029/1000000)⟩, ⟨189, true, (368931/1000000)⟩, ⟨469, true, (472853/1000000)⟩, ⟨279, false, (259217/500000)⟩, ⟨278, false, (193937/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 117, [2], ⟨134, false, (106959/125000)⟩⟩, ⟨.polynomial 97, [36], ⟨135, false, (807217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [61, 96, 56, 104, 51, 99, 63], ⟨368, true, (15987/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 45, 101, 105, 51, 55, 47], ⟨146, true, (416293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 46, 102, 106, 104, 24, 59], ⟨467, true, (114113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 47, 103, 107, 63, 14, 87], ⟨167, true, (48583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [80, 3, 104, 107, 59, 22], ⟨56, true, (202283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 4, 105, 108, 106, 30, 11], ⟨169, true, (33329/200000)⟩⟩]
def state82 : List Endpoint := [⟨169, true, (33329/200000)⟩, ⟨56, true, (202283/1000000)⟩, ⟨167, true, (48583/250000)⟩, ⟨467, true, (114113/1000000)⟩, ⟨146, true, (416293/1000000)⟩, ⟨368, true, (15987/100000)⟩, ⟨135, false, (807217/1000000)⟩, ⟨134, false, (106959/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [81, 47, 29, 108, 57, 100, 54], ⟨378, true, (10891/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [82, 48, 30, 109, 107, 66, 12], ⟨678, true, (76857/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [81, 91, 31, 46, 88, 87], ⟨27, false, (460883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [81, 7, 51, 54, 22, 97, 95], ⟨569, true, (131581/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 17, 105, 55, 115, 60, 111], ⟨16, true, (12827/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [82, 52, 21, 33, 116, 61, 112], ⟨17, true, (119841/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [83, 53, 22, 34, 84, 14], ⟨147, false, (131823/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [84, 54, 23, 35, 84], ⟨479, false, (146391/500000)⟩⟩]
def state83 : List Endpoint := [⟨479, false, (146391/500000)⟩, ⟨147, false, (131823/500000)⟩, ⟨17, true, (119841/500000)⟩, ⟨16, true, (12827/100000)⟩, ⟨569, true, (131581/500000)⟩, ⟨27, false, (460883/1000000)⟩, ⟨678, true, (76857/500000)⟩, ⟨378, true, (10891/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [29, 10, 110, 56, 57, 60, 71], ⟨468, true, (148327/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [23, 48, 110, 111, 37, 29], ⟨246, true, (164629/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [24, 49, 111, 112, 48, 69], ⟨268, true, (90439/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [25, 50, 112, 113, 89, 4, 19], ⟨146, false, (290143/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [26, 51, 113, 114, 89, 4], ⟨469, false, (304437/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [27, 52, 114, 115, 89, 103, 25], ⟨168, false, (449569/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [89, 25, 115, 3, 89], ⟨689, false, (593759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [90, 104, 31, 53, 42, 94], ⟨78, false, (164793/500000)⟩⟩]
def state84 : List Endpoint := [⟨78, false, (164793/500000)⟩, ⟨689, false, (593759/1000000)⟩, ⟨168, false, (449569/1000000)⟩, ⟨469, false, (304437/500000)⟩, ⟨146, false, (290143/500000)⟩, ⟨268, true, (90439/500000)⟩, ⟨246, true, (164629/1000000)⟩, ⟨468, true, (148327/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, false, (164793/500000)⟩, ⟨689, false, (593759/1000000)⟩, ⟨168, false, (449569/1000000)⟩, ⟨469, false, (304437/500000)⟩, ⟨146, false, (290143/500000)⟩, ⟨268, true, (90439/500000)⟩, ⟨246, true, (164629/1000000)⟩, ⟨468, true, (148327/1000000)⟩, ⟨17, true, (119841/500000)⟩, ⟨16, true, (12827/100000)⟩, ⟨569, true, (131581/500000)⟩, ⟨27, false, (460883/1000000)⟩, ⟨678, true, (76857/500000)⟩, ⟨378, true, (10891/62500)⟩, ⟨169, true, (33329/200000)⟩, ⟨56, true, (202283/1000000)⟩, ⟨167, true, (48583/250000)⟩, ⟨467, true, (114113/1000000)⟩, ⟨146, true, (416293/1000000)⟩, ⟨368, true, (15987/100000)⟩, ⟨135, false, (807217/1000000)⟩, ⟨134, false, (106959/125000)⟩, ⟨149, true, (137617/1000000)⟩, ⟨489, true, (126919/1000000)⟩, ⟨189, true, (368931/1000000)⟩, ⟨279, false, (259217/500000)⟩, ⟨278, false, (193937/500000)⟩, ⟨279, true, (386763/1000000)⟩, ⟨258, true, (120183/250000)⟩, ⟨235, true, (175063/500000)⟩, ⟨89, true, (568571/1000000)⟩, ⟨58, true, (240981/500000)⟩, ⟨49, true, (10709/20000)⟩, ⟨39, true, (422173/1000000)⟩, ⟨247, true, (47023/250000)⟩, ⟨578, true, (131529/1000000)⟩, ⟨139, true, (251933/1000000)⟩, ⟨29, true, (79231/500000)⟩, ⟨168, true, (228831/1000000)⟩, ⟨157, true, (175619/1000000)⟩, ⟨137, true, (113073/500000)⟩, ⟨234, true, (6583/50000)⟩, ⟨57, true, (31761/200000)⟩, ⟨278, true, (256203/1000000)⟩, ⟨679, true, (200763/1000000)⟩, ⟨345, true, (192783/1000000)⟩, ⟨46, true, (26547/200000)⟩, ⟨479, true, (158507/1000000)⟩, ⟨126, true, (53141/500000)⟩, ⟨148, true, (75763/250000)⟩, ⟨456, true, (4219/12500)⟩, ⟨356, true, (4037/12500)⟩, ⟨38, true, (2157/6250)⟩, ⟨13, true, (78433/250000)⟩, ⟨35, true, (712489/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨35, false, (856913/1000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (28100083753/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 34, 38, 39, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 59, 61, 63, 64, 68, 69, 71, 73, 74, 77, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 39, 40, 78, 80, 75, 49], ⟨478, true, (293/2500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,1, true⟩, [4, 45, 48, 18, 5, 23], ⟨147, false, (254403/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [58, 73, 37, 41, 56, 55, 54], ⟨37, true, (371093/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 74, 38, 42, 18, 12, 89], ⟨67, true, (112933/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 75, 39, 43, 55, 81, 23], ⟨367, true, (137613/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [6, 75, 49, 17, 55, 80, 79], ⟨457, true, (65649/500000)⟩⟩, ⟨.polynomial 60, [2, 78], ⟨35, true, (712783/1000000)⟩⟩, ⟨.polynomial 61, [89, 24], ⟨124, true, (713963/1000000)⟩⟩]
def state85 : List Endpoint := [⟨124, true, (713963/1000000)⟩, ⟨35, true, (712783/1000000)⟩, ⟨457, true, (65649/500000)⟩, ⟨367, true, (137613/1000000)⟩, ⟨67, true, (112933/1000000)⟩, ⟨37, true, (371093/1000000)⟩, ⟨147, false, (254403/1000000)⟩, ⟨478, true, (293/2500)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 63, [90, 20], ⟨289, true, (188391/250000)⟩⟩, ⟨.polynomial 64, [99, 55, 15], ⟨24, true, (97591/250000)⟩⟩, ⟨.polynomial 123, [100, 25, 94], ⟨25, true, (388283/1000000)⟩⟩, ⟨.polynomial 65, [101, 7, 93], ⟨27, true, (298933/1000000)⟩⟩, ⟨.polynomial 0, [102, 98, 17], ⟨28, true, (183439/500000)⟩⟩, ⟨.polynomial 67, [102, 22, 90], ⟨13, true, (31427/100000)⟩⟩, ⟨.polynomial 68, [103, 100, 33], ⟨38, true, (34587/100000)⟩⟩, ⟨.polynomial 69, [103, 23, 88], ⟨14, true, (212841/500000)⟩⟩]
def state86 : List Endpoint := [⟨14, true, (212841/500000)⟩, ⟨38, true, (34587/100000)⟩, ⟨13, true, (31427/100000)⟩, ⟨28, true, (183439/500000)⟩, ⟨27, true, (298933/1000000)⟩, ⟨25, true, (388283/1000000)⟩, ⟨24, true, (97591/250000)⟩, ⟨289, true, (188391/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 71, [50, 99, 10], ⟨245, true, (41239/100000)⟩⟩, ⟨.polynomial 124, [51, 44, 64], ⟨249, true, (366681/500000)⟩⟩, ⟨.polynomial 73, [102, 99, 28], ⟨259, true, (224581/500000)⟩⟩, ⟨.polynomial 74, [67, 101, 35], ⟨127, true, (196807/500000)⟩⟩, ⟨.polynomial 75, [68, 25, 58], ⟨128, true, (515991/1000000)⟩⟩, ⟨.polynomial 78, [99, 16, 93], ⟨356, true, (323613/1000000)⟩⟩, ⟨.polynomial 79, [35, 98, 92], ⟨389, true, (5629/15625)⟩⟩, ⟨.polynomial 80, [17, 40, 95], ⟨456, true, (338411/1000000)⟩⟩]
def state87 : List Endpoint := [⟨456, true, (338411/1000000)⟩, ⟨389, true, (5629/15625)⟩, ⟨356, true, (323613/1000000)⟩, ⟨128, true, (515991/1000000)⟩, ⟨127, true, (196807/500000)⟩, ⟨259, true, (224581/500000)⟩, ⟨249, true, (366681/500000)⟩, ⟨245, true, (41239/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 81, [97, 23, 95], ⟨148, true, (379/1250)⟩⟩, ⟨.polynomial 84, [59, 106, 7, 107, 50], ⟨246, true, (10331/62500)⟩⟩, ⟨.polynomial 85, [108, 17, 107, 69, 51], ⟨268, true, (90569/500000)⟩⟩, ⟨.polynomial 6, [20, 107, 12, 72, 93], ⟨358, true, (165377/1000000)⟩⟩, ⟨.polynomial 7, [14, 0, 13, 107, 93], ⟨138, true, (4492/15625)⟩⟩, ⟨.polynomial 9, [70, 4, 21, 109, 50], ⟨248, true, (497/4000)⟩⟩, ⟨.polynomial 118, [4, 44, 111, 48, 33], ⟨126, true, (4353/40000)⟩⟩, ⟨.polynomial 128, [28, 102, 39, 44, 31], ⟨137, true, (115717/500000)⟩⟩]
def state88 : List Endpoint := [⟨137, true, (115717/500000)⟩, ⟨126, true, (4353/40000)⟩, ⟨248, true, (497/4000)⟩, ⟨138, true, (4492/15625)⟩, ⟨358, true, (165377/1000000)⟩, ⟨268, true, (90569/500000)⟩, ⟨246, true, (10331/62500)⟩, ⟨148, true, (379/1250)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 99, [66, 102, 59, 31, 58], ⟨479, true, (80981/500000)⟩⟩, ⟨.polynomial 100, [13, 103, 60, 104, 59], ⟨179, true, (187109/1000000)⟩⟩, ⟨.polynomial 18, [71, 58, 121, 25, 95], ⟨129, true, (38967/250000)⟩⟩, ⟨.polynomial 24, [27, 121, 10, 125, 5, 44, 93], ⟨46, true, (133119/1000000)⟩⟩, ⟨.polynomial 101, [60, 126, 27, 45, 1, 122, 94], ⟨69, true, (175189/1000000)⟩⟩, ⟨.polynomial 25, [12, 25, 16, 125, 7, 45, 97], ⟨78, true, (96817/500000)⟩⟩, ⟨.polynomial 102, [113, 35, 10, 126, 118, 80, 38], ⟨345, true, (196187/1000000)⟩⟩, ⟨.polynomial 125, [60, 39, 10, 127, 119, 47, 36], ⟨148, false, (12557/20000)⟩⟩]
def state89 : List Endpoint := [⟨148, false, (12557/20000)⟩, ⟨345, true, (196187/1000000)⟩, ⟨78, true, (96817/500000)⟩, ⟨69, true, (175189/1000000)⟩, ⟨46, true, (133119/1000000)⟩, ⟨129, true, (38967/250000)⟩, ⟨179, true, (187109/1000000)⟩, ⟨479, true, (80981/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨148, false, (12557/20000)⟩, ⟨345, true, (196187/1000000)⟩, ⟨78, true, (96817/500000)⟩, ⟨69, true, (175189/1000000)⟩, ⟨46, true, (133119/1000000)⟩, ⟨179, true, (187109/1000000)⟩, ⟨479, true, (80981/500000)⟩, ⟨137, true, (115717/500000)⟩, ⟨126, true, (4353/40000)⟩, ⟨248, true, (497/4000)⟩, ⟨268, true, (90569/500000)⟩, ⟨246, true, (10331/62500)⟩, ⟨148, true, (379/1250)⟩, ⟨456, true, (338411/1000000)⟩, ⟨389, true, (5629/15625)⟩, ⟨356, true, (323613/1000000)⟩, ⟨127, true, (196807/500000)⟩, ⟨259, true, (224581/500000)⟩, ⟨245, true, (41239/100000)⟩, ⟨14, true, (212841/500000)⟩, ⟨38, true, (34587/100000)⟩, ⟨13, true, (31427/100000)⟩, ⟨28, true, (183439/500000)⟩, ⟨27, true, (298933/1000000)⟩, ⟨25, true, (388283/1000000)⟩, ⟨24, true, (97591/250000)⟩, ⟨289, true, (188391/250000)⟩, ⟨124, true, (713963/1000000)⟩, ⟨35, true, (712783/1000000)⟩, ⟨67, true, (112933/1000000)⟩, ⟨147, false, (254403/1000000)⟩, ⟨478, true, (293/2500)⟩, ⟨78, false, (164793/500000)⟩, ⟨689, false, (593759/1000000)⟩, ⟨168, false, (449569/1000000)⟩, ⟨469, false, (304437/500000)⟩, ⟨146, false, (290143/500000)⟩, ⟨468, true, (148327/1000000)⟩, ⟨17, true, (119841/500000)⟩, ⟨27, false, (460883/1000000)⟩, ⟨678, true, (76857/500000)⟩, ⟨378, true, (10891/62500)⟩, ⟨169, true, (33329/200000)⟩, ⟨167, true, (48583/250000)⟩, ⟨467, true, (114113/1000000)⟩, ⟨146, true, (416293/1000000)⟩, ⟨489, true, (126919/1000000)⟩, ⟨279, true, (386763/1000000)⟩, ⟨258, true, (120183/250000)⟩, ⟨235, true, (175063/500000)⟩, ⟨89, true, (568571/1000000)⟩, ⟨58, true, (240981/500000)⟩, ⟨49, true, (10709/20000)⟩, ⟨39, true, (422173/1000000)⟩, ⟨139, true, (251933/1000000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 51, 52, 53, 54, 56, 57, 58, 63, 67, 68, 69, 70, 71, 72, 73, 76, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 119, [49, 2, 76, 22, 80, 20, 62], ⟨237, true, (82913/500000)⟩⟩, ⟨.polynomial 27, [82, 51, 79, 52, 18, 84, 67], ⟨569, true, (66439/250000)⟩⟩, ⟨.polynomial 28, [81, 52, 49, 85, 80, 4, 68], ⟨679, true, (40721/200000)⟩⟩, ⟨.polynomial 29, [89, 51, 86, 52, 23, 84, 70], ⟨368, true, (31993/200000)⟩⟩, ⟨.polynomial 120, [79, 30, 46, 86, 58, 14, 62], ⟨369, true, (6321/40000)⟩⟩, ⟨.polynomial 109, [74, 16, 31, 49, 52, 42, 40], ⟨278, true, (32587/125000)⟩⟩, ⟨.polynomial 126, [30, 12, 86, 58, 29, 79, 65], ⟨57, true, (40479/250000)⟩⟩, ⟨.polynomial 113, [84, 15, 16, 82, 89, 52, 41], ⟨234, true, (134331/1000000)⟩⟩]
def state90 : List Endpoint := [⟨234, true, (134331/1000000)⟩, ⟨57, true, (40479/250000)⟩, ⟨278, true, (32587/125000)⟩, ⟨369, true, (6321/40000)⟩, ⟨368, true, (31993/200000)⟩, ⟨679, true, (40721/200000)⟩, ⟨569, true, (66439/250000)⟩, ⟨237, true, (82913/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 103, [26, 13, 81, 24, 25, 80, 67], ⟨157, true, (44817/250000)⟩⟩, ⟨.polynomial 88, [36, 92, 28, 19, 97, 46, 77], ⟨168, true, (231511/1000000)⟩⟩, ⟨.polynomial 115, [31, 79, 94, 51, 63, 80, 42], ⟨139, true, (256973/1000000)⟩⟩, ⟨.polynomial 89, [29, 80, 84, 5, 28, 42, 70], ⟨578, true, (132819/1000000)⟩⟩, ⟨.polynomial 90, [37, 17, 31, 59, 100, 18, 72], ⟨79, true, (145303/500000)⟩⟩, ⟨.polynomial 104, [24, 82, 57, 39, 92, 59, 46], ⟨247, true, (95297/500000)⟩⟩, ⟨.polynomial 39, [101, 97, 24], ⟨28, true, (183569/500000)⟩⟩, ⟨.polynomial 41, [101, 98, 11], ⟨38, true, (69193/200000)⟩⟩]
def state91 : List Endpoint := [⟨38, true, (69193/200000)⟩, ⟨28, true, (183569/500000)⟩, ⟨247, true, (95297/500000)⟩, ⟨79, true, (145303/500000)⟩, ⟨578, true, (132819/1000000)⟩, ⟨139, true, (256973/1000000)⟩, ⟨168, true, (231511/1000000)⟩, ⟨157, true, (44817/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 105, [102, 19, 11], ⟨39, true, (213107/500000)⟩⟩, ⟨.polynomial 121, [102, 4, 23], ⟨49, true, (17049/31250)⟩⟩, ⟨.polynomial 43, [11, 20, 6], ⟨58, true, (488369/1000000)⟩⟩, ⟨.polynomial 91, [21, 6, 88], ⟨89, true, (14431/25000)⟩⟩, ⟨.polynomial 122, [19, 100, 96], ⟨235, true, (175913/500000)⟩⟩, ⟨.polynomial 93, [81, 7, 93], ⟨127, false, (586109/1000000)⟩⟩, ⟨.polynomial 46, [8, 69, 28], ⟨249, true, (739319/1000000)⟩⟩, ⟨.polynomial 47, [104, 101, 21], ⟨259, true, (112939/250000)⟩⟩]
def state92 : List Endpoint := [⟨259, true, (112939/250000)⟩, ⟨249, true, (739319/1000000)⟩, ⟨127, false, (586109/1000000)⟩, ⟨235, true, (175913/500000)⟩, ⟨89, true, (14431/25000)⟩, ⟨58, true, (488369/1000000)⟩, ⟨49, true, (17049/31250)⟩, ⟨39, true, (213107/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 127, [104, 18, 12], ⟨258, true, (97303/200000)⟩⟩, ⟨.polynomial 48, [33, 104, 68], ⟨127, true, (396157/1000000)⟩⟩, ⟨.polynomial 49, [105, 104, 23], ⟨279, true, (77921/200000)⟩⟩, ⟨.polynomial 94, [0, 84, 96], ⟨278, false, (48129/125000)⟩⟩, ⟨.polynomial 94, [22, 85, 97], ⟨279, false, (513941/1000000)⟩⟩, ⟨.polynomial 95, [73, 35, 26], ⟨469, true, (1499/3125)⟩⟩, ⟨.polynomial 52, [100, 35, 99], ⟨189, true, (373109/1000000)⟩⟩, ⟨.polynomial 53, [71, 28, 100], ⟨689, true, (450319/1000000)⟩⟩]
def state93 : List Endpoint := [⟨689, true, (450319/1000000)⟩, ⟨189, true, (373109/1000000)⟩, ⟨469, true, (1499/3125)⟩, ⟨279, false, (513941/1000000)⟩, ⟨278, false, (48129/125000)⟩, ⟨279, true, (77921/200000)⟩, ⟨127, true, (396157/1000000)⟩, ⟨258, true, (97303/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨689, true, (450319/1000000)⟩, ⟨189, true, (373109/1000000)⟩, ⟨469, true, (1499/3125)⟩, ⟨279, false, (513941/1000000)⟩, ⟨278, false, (48129/125000)⟩, ⟨279, true, (77921/200000)⟩, ⟨127, true, (396157/1000000)⟩, ⟨258, true, (97303/200000)⟩, ⟨259, true, (112939/250000)⟩, ⟨249, true, (739319/1000000)⟩, ⟨127, false, (586109/1000000)⟩, ⟨235, true, (175913/500000)⟩, ⟨89, true, (14431/25000)⟩, ⟨58, true, (488369/1000000)⟩, ⟨49, true, (17049/31250)⟩, ⟨39, true, (213107/500000)⟩, ⟨38, true, (69193/200000)⟩, ⟨28, true, (183569/500000)⟩, ⟨247, true, (95297/500000)⟩, ⟨79, true, (145303/500000)⟩, ⟨578, true, (132819/1000000)⟩, ⟨139, true, (256973/1000000)⟩, ⟨168, true, (231511/1000000)⟩, ⟨157, true, (44817/250000)⟩, ⟨234, true, (134331/1000000)⟩, ⟨57, true, (40479/250000)⟩, ⟨278, true, (32587/125000)⟩, ⟨679, true, (40721/200000)⟩, ⟨148, false, (12557/20000)⟩, ⟨345, true, (196187/1000000)⟩, ⟨46, true, (133119/1000000)⟩, ⟨479, true, (80981/500000)⟩, ⟨137, true, (115717/500000)⟩, ⟨126, true, (4353/40000)⟩, ⟨248, true, (497/4000)⟩, ⟨268, true, (90569/500000)⟩, ⟨246, true, (10331/62500)⟩, ⟨148, true, (379/1250)⟩, ⟨456, true, (338411/1000000)⟩, ⟨389, true, (5629/15625)⟩, ⟨356, true, (323613/1000000)⟩, ⟨14, true, (212841/500000)⟩, ⟨13, true, (31427/100000)⟩, ⟨289, true, (188391/250000)⟩, ⟨124, true, (713963/1000000)⟩, ⟨35, true, (712783/1000000)⟩, ⟨67, true, (112933/1000000)⟩, ⟨147, false, (254403/1000000)⟩, ⟨478, true, (293/2500)⟩, ⟨146, false, (290143/500000)⟩, ⟨468, true, (148327/1000000)⟩, ⟨17, true, (119841/500000)⟩, ⟨27, false, (460883/1000000)⟩, ⟨378, true, (10891/62500)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨89, false, (51543204313/62500000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 33, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 53, 58, 59, 60, 61, 62, 63, 68, 69, 70, 71, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 116, [38, 49], ⟨145, true, (2929/20000)⟩⟩, ⟨.polynomial 57, [38, 55], ⟨489, true, (126981/1000000)⟩⟩, ⟨.polynomial 111, [3, 30], ⟨149, true, (144119/1000000)⟩⟩, ⟨.polynomial 117, [2], ⟨134, false, (17071/20000)⟩⟩, ⟨.polynomial 97, [33], ⟨135, false, (803813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [57, 83, 51, 91, 21, 86, 58], ⟨368, true, (160441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 41, 88, 92, 47, 50, 43], ⟨146, true, (52283/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 42, 89, 93, 91, 25, 55], ⟨467, true, (57291/500000)⟩⟩]
def state94 : List Endpoint := [⟨467, true, (57291/500000)⟩, ⟨146, true, (52283/125000)⟩, ⟨368, true, (160441/1000000)⟩, ⟨135, false, (803813/1000000)⟩, ⟨134, false, (17071/20000)⟩, ⟨149, true, (144119/1000000)⟩, ⟨489, true, (126981/1000000)⟩, ⟨145, true, (2929/20000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 43, 90, 94, 59, 14, 77], ⟨167, true, (49337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 3, 91, 94, 54, 22], ⟨56, true, (101709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [73, 4, 92, 95, 93, 31, 11], ⟨169, true, (84103/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [73, 42, 30, 95, 27, 87, 50], ⟨378, true, (175751/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [74, 43, 31, 96, 94, 62, 12], ⟨678, true, (154987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 15, 90, 49, 100, 54, 96], ⟨16, true, (128659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 45, 19, 32, 101, 55, 97], ⟨17, true, (60597/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [73, 46, 20, 33, 73], ⟨479, false, (143719/500000)⟩⟩]
def state95 : List Endpoint := [⟨479, false, (143719/500000)⟩, ⟨17, true, (60597/250000)⟩, ⟨16, true, (128659/1000000)⟩, ⟨678, true, (154987/1000000)⟩, ⟨378, true, (175751/1000000)⟩, ⟨169, true, (84103/500000)⟩, ⟨56, true, (101709/500000)⟩, ⟨167, true, (49337/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [26, 7, 94, 49, 50, 53, 64], ⟨468, true, (149087/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [20, 44, 94, 95, 35, 26], ⟨246, true, (10517/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [21, 45, 95, 96, 44, 61], ⟨268, true, (36707/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [22, 46, 96, 97, 78, 66, 16], ⟨146, false, (287453/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [23, 47, 97, 98, 78, 4], ⟨469, false, (121129/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [24, 48, 98, 99, 78, 90, 22], ⟨168, false, (111371/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [78, 22, 99, 3, 78], ⟨689, false, (295551/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [79, 91, 28, 49, 40, 83], ⟨78, false, (163311/500000)⟩⟩]
def state96 : List Endpoint := [⟨78, false, (163311/500000)⟩, ⟨689, false, (295551/500000)⟩, ⟨168, false, (111371/250000)⟩, ⟨469, false, (121129/200000)⟩, ⟨146, false, (287453/500000)⟩, ⟨268, true, (36707/200000)⟩, ⟨246, true, (10517/62500)⟩, ⟨468, true, (149087/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 47, 56, 99, 100, 97, 61], ⟨478, true, (117319/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [80, 94, 45, 48, 70, 67, 41], ⟨37, true, (371829/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [81, 95, 46, 49, 16, 12, 108], ⟨67, true, (22641/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [82, 96, 47, 50, 67, 101, 21], ⟨367, true, (138161/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [5, 96, 55, 15, 66, 101, 100], ⟨457, true, (131611/1000000)⟩⟩, ⟨.polynomial 60, [2, 99], ⟨35, true, (142611/200000)⟩⟩, ⟨.polynomial 61, [108, 22], ⟨124, true, (11163/15625)⟩⟩, ⟨.polynomial 63, [109, 18], ⟨289, true, (754837/1000000)⟩⟩]
def state97 : List Endpoint := [⟨289, true, (754837/1000000)⟩, ⟨124, true, (11163/15625)⟩, ⟨35, true, (142611/200000)⟩, ⟨457, true, (131611/1000000)⟩, ⟨367, true, (138161/1000000)⟩, ⟨67, true, (22641/200000)⟩, ⟨37, true, (371829/1000000)⟩, ⟨478, true, (117319/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨289, true, (754837/1000000)⟩, ⟨124, true, (11163/15625)⟩, ⟨35, true, (142611/200000)⟩, ⟨457, true, (131611/1000000)⟩, ⟨367, true, (138161/1000000)⟩, ⟨67, true, (22641/200000)⟩, ⟨37, true, (371829/1000000)⟩, ⟨478, true, (117319/1000000)⟩, ⟨78, false, (163311/500000)⟩, ⟨689, false, (295551/500000)⟩, ⟨168, false, (111371/250000)⟩, ⟨469, false, (121129/200000)⟩, ⟨146, false, (287453/500000)⟩, ⟨268, true, (36707/200000)⟩, ⟨246, true, (10517/62500)⟩, ⟨468, true, (149087/1000000)⟩, ⟨17, true, (60597/250000)⟩, ⟨16, true, (128659/1000000)⟩, ⟨678, true, (154987/1000000)⟩, ⟨378, true, (175751/1000000)⟩, ⟨169, true, (84103/500000)⟩, ⟨56, true, (101709/500000)⟩, ⟨167, true, (49337/250000)⟩, ⟨467, true, (57291/500000)⟩, ⟨146, true, (52283/125000)⟩, ⟨368, true, (160441/1000000)⟩, ⟨134, false, (17071/20000)⟩, ⟨489, true, (126981/1000000)⟩, ⟨279, false, (513941/1000000)⟩, ⟨278, false, (48129/125000)⟩, ⟨279, true, (77921/200000)⟩, ⟨258, true, (97303/200000)⟩, ⟨259, true, (112939/250000)⟩, ⟨235, true, (175913/500000)⟩, ⟨89, true, (14431/25000)⟩, ⟨58, true, (488369/1000000)⟩, ⟨49, true, (17049/31250)⟩, ⟨39, true, (213107/500000)⟩, ⟨247, true, (95297/500000)⟩, ⟨168, true, (231511/1000000)⟩, ⟨234, true, (134331/1000000)⟩, ⟨57, true, (40479/250000)⟩, ⟨278, true, (32587/125000)⟩, ⟨345, true, (196187/1000000)⟩, ⟨46, true, (133119/1000000)⟩, ⟨479, true, (80981/500000)⟩, ⟨126, true, (4353/40000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨128, false, (830334109927/1000000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨34, false, (160804035003/200000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 35, 36, 37, 39, 40, 43, 44, 45, 46, 47, 50, 54, 56, 57, 58, 61, 62, 63, 65, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 64, [78, 44, 14], ⟨24, true, (394391/1000000)⟩⟩, ⟨.polynomial 123, [79, 22, 73], ⟨25, true, (194709/500000)⟩⟩, ⟨.polynomial 65, [80, 7, 72], ⟨27, true, (59841/200000)⟩⟩, ⟨.polynomial 0, [81, 77, 16], ⟨28, true, (73907/200000)⟩⟩, ⟨.polynomial 67, [81, 21, 70], ⟨13, true, (314659/1000000)⟩⟩, ⟨.polynomial 68, [82, 79, 30], ⟨38, true, (346441/1000000)⟩⟩, ⟨.polynomial 69, [82, 22, 69], ⟨14, true, (107097/250000)⟩⟩, ⟨.polynomial 71, [45, 78, 10], ⟨245, true, (83041/200000)⟩⟩]
def state98 : List Endpoint := [⟨245, true, (83041/200000)⟩, ⟨14, true, (107097/250000)⟩, ⟨38, true, (346441/1000000)⟩, ⟨13, true, (314659/1000000)⟩, ⟨28, true, (73907/200000)⟩, ⟨27, true, (59841/200000)⟩, ⟨25, true, (194709/500000)⟩, ⟨24, true, (394391/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 124, [46, 38, 53], ⟨249, true, (742161/1000000)⟩⟩, ⟨.polynomial 74, [55, 79, 31], ⟨127, true, (399173/1000000)⟩⟩, ⟨.polynomial 75, [56, 23, 49], ⟨128, true, (523871/1000000)⟩⟩, ⟨.polynomial 78, [78, 15, 73], ⟨356, true, (324161/1000000)⟩⟩, ⟨.polynomial 80, [15, 35, 74], ⟨456, true, (339193/1000000)⟩⟩, ⟨.polynomial 81, [76, 20, 74], ⟨148, true, (303319/1000000)⟩⟩, ⟨.polynomial 84, [52, 83, 5, 84, 42], ⟨246, true, (84393/500000)⟩⟩, ⟨.polynomial 85, [85, 15, 84, 57, 43], ⟨268, true, (36753/200000)⟩⟩]
def state99 : List Endpoint := [⟨268, true, (36753/200000)⟩, ⟨246, true, (84393/500000)⟩, ⟨148, true, (303319/1000000)⟩, ⟨456, true, (339193/1000000)⟩, ⟨356, true, (324161/1000000)⟩, ⟨128, true, (523871/1000000)⟩, ⟨127, true, (399173/1000000)⟩, ⟨249, true, (742161/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 6, [18, 84, 10, 59, 72], ⟨358, true, (41753/250000)⟩⟩, ⟨.polynomial 9, [57, 3, 18, 85, 43], ⟨248, true, (62789/500000)⟩⟩, ⟨.polynomial 118, [3, 38, 87, 42, 29], ⟨126, true, (111103/1000000)⟩⟩, ⟨.polynomial 129, [25, 26, 95, 38, 27], ⟨347, true, (91799/500000)⟩⟩, ⟨.polynomial 128, [26, 81, 36, 39, 28], ⟨137, true, (236297/1000000)⟩⟩, ⟨.polynomial 99, [59, 81, 51, 28, 50], ⟨479, true, (41187/250000)⟩⟩, ⟨.polynomial 100, [12, 82, 52, 83, 51], ⟨179, true, (4763/25000)⟩⟩, ⟨.polynomial 24, [24, 97, 9, 101, 5, 40, 73], ⟨46, true, (133449/1000000)⟩⟩]
def state100 : List Endpoint := [⟨46, true, (133449/1000000)⟩, ⟨179, true, (4763/25000)⟩, ⟨479, true, (41187/250000)⟩, ⟨137, true, (236297/1000000)⟩, ⟨347, true, (91799/500000)⟩, ⟨126, true, (111103/1000000)⟩, ⟨248, true, (62789/500000)⟩, ⟨358, true, (41753/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 25, [10, 21, 13, 100, 6, 40, 76], ⟨78, true, (195369/1000000)⟩⟩, ⟨.polynomial 102, [90, 31, 8, 101, 93, 66, 33], ⟨345, true, (24941/125000)⟩⟩, ⟨.polynomial 119, [59, 1, 93, 22, 97, 20, 79], ⟨237, true, (523/3125)⟩⟩, ⟨.polynomial 27, [99, 61, 96, 62, 59, 101, 84], ⟨569, true, (33611/125000)⟩⟩, ⟨.polynomial 28, [98, 62, 58, 102, 97, 3, 85], ⟨679, true, (3218/15625)⟩⟩, ⟨.polynomial 29, [106, 60, 103, 62, 23, 101, 87], ⟨368, true, (8053/50000)⟩⟩, ⟨.polynomial 109, [90, 15, 30, 53, 60, 45, 41], ⟨278, true, (264631/1000000)⟩⟩, ⟨.polynomial 126, [29, 9, 102, 67, 28, 95, 82], ⟨57, true, (41123/250000)⟩⟩]
def state101 : List Endpoint := [⟨57, true, (41123/250000)⟩, ⟨278, true, (264631/1000000)⟩, ⟨368, true, (8053/50000)⟩, ⟨679, true, (3218/15625)⟩, ⟨569, true, (33611/125000)⟩, ⟨237, true, (523/3125)⟩, ⟨345, true, (24941/125000)⟩, ⟨78, true, (195369/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨57, true, (41123/250000)⟩, ⟨278, true, (264631/1000000)⟩, ⟨368, true, (8053/50000)⟩, ⟨679, true, (3218/15625)⟩, ⟨569, true, (33611/125000)⟩, ⟨237, true, (523/3125)⟩, ⟨345, true, (24941/125000)⟩, ⟨78, true, (195369/1000000)⟩, ⟨46, true, (133449/1000000)⟩, ⟨179, true, (4763/25000)⟩, ⟨479, true, (41187/250000)⟩, ⟨137, true, (236297/1000000)⟩, ⟨347, true, (91799/500000)⟩, ⟨126, true, (111103/1000000)⟩, ⟨248, true, (62789/500000)⟩, ⟨268, true, (36753/200000)⟩, ⟨246, true, (84393/500000)⟩, ⟨148, true, (303319/1000000)⟩, ⟨456, true, (339193/1000000)⟩, ⟨356, true, (324161/1000000)⟩, ⟨127, true, (399173/1000000)⟩, ⟨245, true, (83041/200000)⟩, ⟨14, true, (107097/250000)⟩, ⟨13, true, (314659/1000000)⟩, ⟨24, true, (394391/1000000)⟩, ⟨289, true, (754837/1000000)⟩, ⟨124, true, (11163/15625)⟩, ⟨35, true, (142611/200000)⟩, ⟨478, true, (117319/1000000)⟩, ⟨78, false, (163311/500000)⟩, ⟨689, false, (295551/500000)⟩, ⟨168, false, (111371/250000)⟩, ⟨146, false, (287453/500000)⟩, ⟨468, true, (149087/1000000)⟩, ⟨17, true, (60597/250000)⟩, ⟨678, true, (154987/1000000)⟩, ⟨378, true, (175751/1000000)⟩, ⟨167, true, (49337/250000)⟩, ⟨467, true, (57291/500000)⟩, ⟨146, true, (52283/125000)⟩, ⟨489, true, (126981/1000000)⟩, ⟨279, true, (77921/200000)⟩, ⟨259, true, (112939/250000)⟩, ⟨39, true, (213107/500000)⟩, ⟨189, false, (2972807673/5000000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨38, false, (21965941657/40000000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨24, false, (135889583727/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 27, 31, 32, 33, 34, 39, 40, 41, 42, 44, 47, 48, 50, 51, 54, 55, 56, 59, 62, 64, 69, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 113, [63, 13, 14, 61, 68, 39, 31], ⟨234, true, (136727/1000000)⟩⟩, ⟨.polynomial 103, [22, 10, 60, 21, 43, 59, 48], ⟨157, true, (182381/1000000)⟩⟩, ⟨.polynomial 88, [28, 71, 24, 17, 76, 35, 56], ⟨168, true, (234057/1000000)⟩⟩, ⟨.polynomial 115, [26, 58, 73, 39, 46, 59, 32], ⟨139, true, (4078/15625)⟩⟩, ⟨.polynomial 89, [25, 59, 63, 5, 46, 32, 51], ⟨578, true, (66977/500000)⟩⟩, ⟨.polynomial 90, [29, 14, 27, 46, 79, 15, 53], ⟨79, true, (3699/12500)⟩⟩, ⟨.polynomial 104, [22, 61, 44, 31, 71, 46, 36], ⟨247, true, (38571/200000)⟩⟩, ⟨.polynomial 41, [79, 76, 9], ⟨38, true, (17353/50000)⟩⟩]
def state102 : List Endpoint := [⟨38, true, (17353/50000)⟩, ⟨247, true, (38571/200000)⟩, ⟨79, true, (3699/12500)⟩, ⟨578, true, (66977/500000)⟩, ⟨139, true, (4078/15625)⟩, ⟨168, true, (234057/1000000)⟩, ⟨157, true, (182381/1000000)⟩, ⟨234, true, (136727/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 43, [8, 15, 3], ⟨58, true, (98763/200000)⟩⟩, ⟨.polynomial 91, [16, 3, 64], ⟨89, true, (584289/1000000)⟩⟩, ⟨.polynomial 122, [15, 76, 72], ⟨235, true, (4417/12500)⟩⟩, ⟨.polynomial 93, [59, 4, 69], ⟨127, false, (72981/125000)⟩⟩, ⟨.polynomial 46, [5, 53, 22], ⟨249, true, (93401/125000)⟩⟩, ⟨.polynomial 47, [80, 77, 17], ⟨259, true, (56861/125000)⟩⟩, ⟨.polynomial 127, [80, 15, 9], ⟨258, true, (98317/200000)⟩⟩, ⟨.polynomial 48, [28, 80, 52], ⟨127, true, (401451/1000000)⟩⟩]
def state103 : List Endpoint := [⟨127, true, (401451/1000000)⟩, ⟨258, true, (98317/200000)⟩, ⟨259, true, (56861/125000)⟩, ⟨249, true, (93401/125000)⟩, ⟨127, false, (72981/125000)⟩, ⟨235, true, (4417/12500)⟩, ⟨89, true, (584289/1000000)⟩, ⟨58, true, (98763/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 49, [81, 80, 19], ⟨279, true, (24497/62500)⟩⟩, ⟨.polynomial 94, [0, 63, 72], ⟨278, false, (76537/200000)⟩⟩, ⟨.polynomial 94, [19, 64, 73], ⟨279, false, (255003/500000)⟩⟩, ⟨.polynomial 130, [31, 30, 77], ⟨134, true, (102579/200000)⟩⟩, ⟨.polynomial 95, [58, 30, 23], ⟨469, true, (242641/500000)⟩⟩, ⟨.polynomial 52, [77, 30, 76], ⟨189, true, (9413/25000)⟩⟩, ⟨.polynomial 53, [57, 25, 77], ⟨689, true, (453939/1000000)⟩⟩, ⟨.polynomial 116, [41, 55], ⟨145, true, (148573/1000000)⟩⟩]
def state104 : List Endpoint := [⟨145, true, (148573/1000000)⟩, ⟨689, true, (453939/1000000)⟩, ⟨189, true, (9413/25000)⟩, ⟨469, true, (242641/500000)⟩, ⟨134, true, (102579/200000)⟩, ⟨279, false, (255003/500000)⟩, ⟨278, false, (76537/200000)⟩, ⟨279, true, (24497/62500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 57, [41, 68], ⟨489, true, (127031/1000000)⟩⟩, ⟨.polynomial 117, [1], ⟨134, false, (851427/1000000)⟩⟩, ⟨.polynomial 97, [32], ⟨135, false, (100059/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 42, 96, 100, 49, 53, 44], ⟨146, true, (104991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 43, 97, 101, 99, 21, 56], ⟨467, true, (28751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 44, 98, 102, 63, 13, 85], ⟨167, true, (6249/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 32, 99, 102, 57, 21], ⟨56, true, (204387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [82, 33, 100, 103, 101, 27, 9], ⟨169, true, (21183/125000)⟩⟩]
def state105 : List Endpoint := [⟨169, true, (21183/125000)⟩, ⟨56, true, (204387/1000000)⟩, ⟨167, true, (6249/31250)⟩, ⟨467, true, (28751/250000)⟩, ⟨146, true, (104991/250000)⟩, ⟨135, false, (100059/125000)⟩, ⟨134, false, (851427/1000000)⟩, ⟨489, true, (127031/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨169, true, (21183/125000)⟩, ⟨56, true, (204387/1000000)⟩, ⟨167, true, (6249/31250)⟩, ⟨467, true, (28751/250000)⟩, ⟨146, true, (104991/250000)⟩, ⟨135, false, (100059/125000)⟩, ⟨134, false, (851427/1000000)⟩, ⟨489, true, (127031/1000000)⟩, ⟨689, true, (453939/1000000)⟩, ⟨469, true, (242641/500000)⟩, ⟨134, true, (102579/200000)⟩, ⟨279, false, (255003/500000)⟩, ⟨278, false, (76537/200000)⟩, ⟨279, true, (24497/62500)⟩, ⟨258, true, (98317/200000)⟩, ⟨259, true, (56861/125000)⟩, ⟨249, true, (93401/125000)⟩, ⟨127, false, (72981/125000)⟩, ⟨235, true, (4417/12500)⟩, ⟨89, true, (584289/1000000)⟩, ⟨58, true, (98763/200000)⟩, ⟨38, true, (17353/50000)⟩, ⟨247, true, (38571/200000)⟩, ⟨79, true, (3699/12500)⟩, ⟨578, true, (66977/500000)⟩, ⟨168, true, (234057/1000000)⟩, ⟨157, true, (182381/1000000)⟩, ⟨234, true, (136727/1000000)⟩, ⟨278, true, (264631/1000000)⟩, ⟨368, true, (8053/50000)⟩, ⟨679, true, (3218/15625)⟩, ⟨46, true, (133449/1000000)⟩, ⟨479, true, (41187/250000)⟩, ⟨137, true, (236297/1000000)⟩, ⟨347, true, (91799/500000)⟩, ⟨126, true, (111103/1000000)⟩, ⟨248, true, (62789/500000)⟩, ⟨246, true, (84393/500000)⟩, ⟨148, true, (303319/1000000)⟩, ⟨456, true, (339193/1000000)⟩, ⟨356, true, (324161/1000000)⟩, ⟨14, true, (107097/250000)⟩, ⟨289, true, (754837/1000000)⟩, ⟨478, true, (117319/1000000)⟩, ⟨468, true, (149087/1000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨289, false, (867637/1000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨49, false, (49716330187/62500000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 54, 57, 60, 65, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [50, 32, 23, 68, 66, 44, 8], ⟨678, true, (156063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 10, 63, 38, 72, 42, 68], ⟨16, true, (128949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 34, 15, 24, 73, 43, 69], ⟨17, true, (24451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [50, 35, 16, 25, 50], ⟨479, false, (28283/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [21, 6, 67, 39, 31, 14, 38], ⟨346, true, (41113/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [22, 7, 68, 40, 41, 43, 48], ⟨468, true, (5991/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [17, 36, 68, 69, 28, 22], ⟨246, true, (171421/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [18, 37, 69, 70, 35, 49], ⟨268, true, (1859/10000)⟩⟩]
def state106 : List Endpoint := [⟨268, true, (1859/10000)⟩, ⟨246, true, (171421/1000000)⟩, ⟨468, true, (5991/40000)⟩, ⟨346, true, (41113/200000)⟩, ⟨479, false, (28283/100000)⟩, ⟨17, true, (24451/100000)⟩, ⟨16, true, (128949/1000000)⟩, ⟨678, true, (156063/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [19, 38, 70, 71, 55, 4], ⟨469, false, (602783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [55, 17, 71, 1, 55], ⟨689, false, (588737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 36, 43, 70, 71, 68, 48], ⟨478, true, (23487/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 6,9, false⟩, [2, 41, 43, 14, 2], ⟨679, false, (323031/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 66, 36, 38, 13, 10, 78], ⟨67, true, (56717/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 67, 37, 39, 53, 72, 42], ⟨367, true, (17333/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,5, false⟩, [4, 67, 44, 13, 53, 72, 71], ⟨457, true, (131889/1000000)⟩⟩, ⟨.polynomial 60, [2, 70], ⟨35, true, (178321/250000)⟩⟩]
def state107 : List Endpoint := [⟨35, true, (178321/250000)⟩, ⟨457, true, (131889/1000000)⟩, ⟨367, true, (17333/125000)⟩, ⟨67, true, (56717/500000)⟩, ⟨679, false, (323031/1000000)⟩, ⟨478, true, (23487/200000)⟩, ⟨689, false, (588737/1000000)⟩, ⟨469, false, (602783/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 61, [79, 19], ⟨124, true, (357427/500000)⟩⟩, ⟨.polynomial 63, [80, 16], ⟨289, true, (755913/1000000)⟩⟩, ⟨.polynomial 64, [88, 49, 11], ⟨24, true, (39787/100000)⟩⟩, ⟨.polynomial 65, [89, 6, 82], ⟨27, true, (149717/500000)⟩⟩, ⟨.polynomial 0, [90, 86, 12], ⟨28, true, (3719/10000)⟩⟩, ⟨.polynomial 66, [90, 52, 16], ⟨34, true, (216007/500000)⟩⟩, ⟨.polynomial 67, [91, 20, 81], ⟨13, true, (314949/1000000)⟩⟩, ⟨.polynomial 69, [91, 20, 79], ⟨14, true, (43051/100000)⟩⟩]
def state108 : List Endpoint := [⟨14, true, (43051/100000)⟩, ⟨13, true, (314949/1000000)⟩, ⟨34, true, (216007/500000)⟩, ⟨28, true, (3719/10000)⟩, ⟨27, true, (149717/500000)⟩, ⟨24, true, (39787/100000)⟩, ⟨289, true, (755913/1000000)⟩, ⟨124, true, (357427/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 71, [46, 88, 9], ⟨245, true, (26109/62500)⟩⟩, ⟨.polynomial 108, [18, 87, 34], ⟨249, true, (749703/1000000)⟩⟩, ⟨.polynomial 74, [61, 89, 28], ⟨127, true, (404071/1000000)⟩⟩, ⟨.polynomial 75, [62, 19, 52], ⟨128, true, (26553/50000)⟩⟩, ⟨.polynomial 78, [88, 14, 83], ⟨356, true, (40583/125000)⟩⟩, ⟨.polynomial 81, [85, 18, 83], ⟨148, true, (60687/200000)⟩⟩, ⟨.polynomial 131, [33, 62, 60], ⟨469, true, (60713/125000)⟩⟩, ⟨.polynomial 84, [53, 93, 5, 94, 42], ⟨246, true, (42969/250000)⟩⟩]
def state109 : List Endpoint := [⟨246, true, (42969/250000)⟩, ⟨469, true, (60713/125000)⟩, ⟨148, true, (60687/200000)⟩, ⟨356, true, (40583/125000)⟩, ⟨128, true, (26553/50000)⟩, ⟨127, true, (404071/1000000)⟩, ⟨249, true, (749703/1000000)⟩, ⟨245, true, (26109/62500)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨246, true, (42969/250000)⟩, ⟨469, true, (60713/125000)⟩, ⟨148, true, (60687/200000)⟩, ⟨356, true, (40583/125000)⟩, ⟨128, true, (26553/50000)⟩, ⟨127, true, (404071/1000000)⟩, ⟨245, true, (26109/62500)⟩, ⟨14, true, (43051/100000)⟩, ⟨13, true, (314949/1000000)⟩, ⟨34, true, (216007/500000)⟩, ⟨28, true, (3719/10000)⟩, ⟨27, true, (149717/500000)⟩, ⟨24, true, (39787/100000)⟩, ⟨289, true, (755913/1000000)⟩, ⟨124, true, (357427/500000)⟩, ⟨35, true, (178321/250000)⟩, ⟨679, false, (323031/1000000)⟩, ⟨478, true, (23487/200000)⟩, ⟨689, false, (588737/1000000)⟩, ⟨469, false, (602783/1000000)⟩, ⟨468, true, (5991/40000)⟩, ⟨17, true, (24451/100000)⟩, ⟨678, true, (156063/1000000)⟩, ⟨169, true, (21183/125000)⟩, ⟨167, true, (6249/31250)⟩, ⟨467, true, (28751/250000)⟩, ⟨146, true, (104991/250000)⟩, ⟨134, false, (851427/1000000)⟩, ⟨489, true, (127031/1000000)⟩, ⟨279, false, (255003/500000)⟩, ⟨278, false, (76537/200000)⟩, ⟨279, true, (24497/62500)⟩, ⟨258, true, (98317/200000)⟩, ⟨259, true, (56861/125000)⟩, ⟨235, true, (4417/12500)⟩, ⟨89, true, (584289/1000000)⟩, ⟨58, true, (98763/200000)⟩, ⟨38, true, (17353/50000)⟩, ⟨247, true, (38571/200000)⟩, ⟨234, true, (136727/1000000)⟩, ⟨278, true, (264631/1000000)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨124, false, (869702837017/1000000000000)⟩, ⟨58, false, (5053537291/6250000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨25, false, (85515124621/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 26, 29, 31, 32, 34, 35, 36, 38, 39, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 59, 60, 77, 79, 80, 81, 83, 84, 85, 86, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.polynomial 85, [54, 13, 53, 40, 29], ⟨268, true, (186097/1000000)⟩⟩, ⟨.polynomial 86, [10, 3, 8, 53, 28], ⟨48, true, (100493/500000)⟩⟩, ⟨.polynomial 9, [41, 4, 16, 54, 29], ⟨248, true, (126809/1000000)⟩⟩, ⟨.polynomial 118, [3, 26, 56, 29, 22], ⟨126, true, (56557/500000)⟩⟩, ⟨.polynomial 132, [58, 5, 57, 29, 20], ⟨246, true, (86471/500000)⟩⟩, ⟨.polynomial 99, [43, 52, 36, 22, 35], ⟨479, true, (83573/500000)⟩⟩, ⟨.polynomial 100, [11, 53, 37, 54, 36], ⟨179, true, (193449/1000000)⟩⟩, ⟨.polynomial 25, [9, 18, 11, 66, 4, 28, 50], ⟨78, true, (19691/100000)⟩⟩]
def state110 : List Endpoint := [⟨78, true, (19691/100000)⟩, ⟨179, true, (193449/1000000)⟩, ⟨479, true, (83573/500000)⟩, ⟨246, true, (86471/500000)⟩, ⟨126, true, (56557/500000)⟩, ⟨248, true, (126809/1000000)⟩, ⟨48, true, (100493/500000)⟩, ⟨268, true, (186097/1000000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 119, [42, 0, 59, 18, 63, 45, 52], ⟨237, true, (168747/1000000)⟩⟩, ⟨.polynomial 27, [65, 44, 62, 45, 42, 66, 54], ⟨569, true, (271657/1000000)⟩⟩, ⟨.polynomial 28, [64, 45, 41, 67, 63, 2, 55], ⟨679, true, (20789/100000)⟩⟩, ⟨.polynomial 29, [71, 43, 68, 45, 48, 67, 57], ⟨368, true, (81021/500000)⟩⟩, ⟨.polynomial 109, [59, 7, 25, 37, 43, 32, 31], ⟨278, true, (26829/100000)⟩⟩, ⟨.polynomial 103, [19, 6, 63, 18, 46, 62, 55], ⟨157, true, (18521/100000)⟩⟩, ⟨.polynomial 89, [20, 61, 64, 1, 47, 31, 56], ⟨578, true, (135103/1000000)⟩⟩, ⟨.polynomial 90, [27, 8, 22, 46, 77, 9, 58], ⟨79, true, (300391/1000000)⟩⟩]
def state111 : List Endpoint := [⟨79, true, (300391/1000000)⟩, ⟨578, true, (135103/1000000)⟩, ⟨157, true, (18521/100000)⟩, ⟨278, true, (26829/100000)⟩, ⟨368, true, (81021/500000)⟩, ⟨679, true, (20789/100000)⟩, ⟨569, true, (271657/1000000)⟩, ⟨237, true, (168747/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨79, true, (300391/1000000)⟩, ⟨578, true, (135103/1000000)⟩, ⟨157, true, (18521/100000)⟩, ⟨278, true, (26829/100000)⟩, ⟨368, true, (81021/500000)⟩, ⟨679, true, (20789/100000)⟩, ⟨569, true, (271657/1000000)⟩, ⟨237, true, (168747/1000000)⟩, ⟨179, true, (193449/1000000)⟩, ⟨479, true, (83573/500000)⟩, ⟨246, true, (86471/500000)⟩, ⟨126, true, (56557/500000)⟩, ⟨48, true, (100493/500000)⟩, ⟨268, true, (186097/1000000)⟩, ⟨148, true, (60687/200000)⟩, ⟨356, true, (40583/125000)⟩, ⟨14, true, (43051/100000)⟩, ⟨13, true, (314949/1000000)⟩, ⟨289, true, (755913/1000000)⟩, ⟨124, true, (357427/500000)⟩, ⟨35, true, (178321/250000)⟩, ⟨478, true, (23487/200000)⟩, ⟨689, false, (588737/1000000)⟩, ⟨678, true, (156063/1000000)⟩, ⟨167, true, (6249/31250)⟩, ⟨467, true, (28751/250000)⟩, ⟨489, true, (127031/1000000)⟩, ⟨279, true, (24497/62500)⟩, ⟨158, false, (92825600599/125000000000)⟩, ⟨249, false, (867637/1000000)⟩, ⟨28, false, (20992360213/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 18, 19, 23, 24, 29, 30, 31, 33, 34, 38, 40, 41, 44, 47, 57, 58, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 104, [10, 31, 25, 18, 37, 26, 22], ⟨247, true, (39009/200000)⟩⟩, ⟨.polynomial 39, [45, 41, 14], ⟨28, true, (372097/1000000)⟩⟩, ⟨.polynomial 41, [45, 42, 6], ⟨38, true, (174021/500000)⟩⟩, ⟨.polynomial 121, [45, 3, 12], ⟨49, true, (560537/1000000)⟩⟩, ⟨.polynomial 122, [11, 42, 38], ⟨235, true, (354747/1000000)⟩⟩, ⟨.polynomial 46, [4, 34, 14], ⟨279, false, (252723/500000)⟩⟩, ⟨.polynomial 46, [5, 33, 15], ⟨249, true, (754143/1000000)⟩⟩, ⟨.polynomial 47, [46, 43, 13], ⟨259, true, (457657/1000000)⟩⟩]
def state112 : List Endpoint := [⟨259, true, (457657/1000000)⟩, ⟨249, true, (754143/1000000)⟩, ⟨279, false, (252723/500000)⟩, ⟨235, true, (354747/1000000)⟩, ⟨49, true, (560537/1000000)⟩, ⟨38, true, (174021/500000)⟩, ⟨28, true, (372097/1000000)⟩, ⟨247, true, (39009/200000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 127, [46, 11, 9], ⟨258, true, (496393/1000000)⟩⟩, ⟨.polynomial 48, [20, 46, 33], ⟨127, true, (203041/500000)⟩⟩, ⟨.polynomial 49, [47, 46, 15], ⟨279, true, (39389/100000)⟩⟩, ⟨.polynomial 95, [36, 20, 16], ⟨469, true, (12251/25000)⟩⟩, ⟨.polynomial 52, [44, 20, 43], ⟨189, true, (379449/1000000)⟩⟩, ⟨.polynomial 53, [36, 18, 44], ⟨689, true, (456953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [44, 27, 54, 58, 56, 13, 35], ⟨467, true, (115413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 3, 51, 25, 60, 31, 56], ⟨16, true, (16147/125000)⟩⟩]
def state113 : List Endpoint := [⟨16, true, (16147/125000)⟩, ⟨467, true, (115413/1000000)⟩, ⟨689, true, (456953/1000000)⟩, ⟨189, true, (379449/1000000)⟩, ⟨469, true, (12251/25000)⟩, ⟨279, true, (39389/100000)⟩, ⟨127, true, (203041/500000)⟩, ⟨258, true, (496393/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 25, 5, 15, 61, 32, 57], ⟨17, true, (123111/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [11, 22, 53, 54, 16, 10], ⟨246, true, (87323/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [12, 23, 54, 55, 21, 36], ⟨268, true, (188449/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 51, 20, 21, 39, 36, 16], ⟨37, true, (11659/31250)⟩⟩]
def state114 : List Endpoint := [⟨37, true, (11659/31250)⟩, ⟨268, true, (188449/1000000)⟩, ⟨246, true, (87323/500000)⟩, ⟨17, true, (123111/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-174021/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-178321/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-100493/500000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-560537/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-43051/100000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-354747/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-496393/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-755913/1000000),[])]
def factor10 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-754143/1000000),[])]
def factor11 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-357427/500000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-457657/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-60687/200000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-379449/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-11659/31250),[])]
def factor22 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-203041/500000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-39389/100000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-40583/125000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-83573/500000),[])]
def factor26 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[7]), (1,[0])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor33 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-372097/1000000),[])]
def factor34 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-314949/1000000),[])]
def factor35 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-16147/125000),[])]
def factor36 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-188449/1000000),[])]
def factor38 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[5]),(-1,[3])]
def factor40 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation42
def factor42 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor43 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-87323/500000),[])]
def factor44 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-123111/500000),[])]
def factor45 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-115413/1000000),[])]
def factor46 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-456953/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (174021/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((174021/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (178321/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((178321/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (100493/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((100493/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (560537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((560537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (43051/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((43051/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (354747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((354747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (496393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((496393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (755913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((755913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (754143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((754143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (357427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((357427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (457657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((457657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (60687/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((60687/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (379449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((379449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (11659/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((11659/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (203041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((203041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (39389/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((39389/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (40583/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((40583/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (83573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((83573/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨28, true, (372097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((372097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (314949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((314949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (16147/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((16147/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (188449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((188449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨246, true, (87323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((87323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (123111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((123111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (115413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((115413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (456953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((456953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((337969/1000000),(181253/500000)), ((191127/1000000),(54731/200000)), ((20227/31250),(811909/1000000)), ((59133/100000),(99127/125000)), ((40549/62500),(163501/200000)), ((736941/1000000),(751541/1000000)), ((4723/15625),(25831/62500)), ((15247/62500),(32671/125000)), ((623823/1000000),(331239/500000)), ((260861/500000),(310997/500000)), ((960549/1000000),1), ((298577/1000000),(5226/15625)), ((265509/1000000),(9037/31250)), ((494811/500000),1)]

def box0 : Box := [((85167/500000),(55143/125000)), ((132607/1000000),(519917/1000000)), ((576793/1000000),(856913/1000000)), ((17183/40000),(856913/1000000)), ((56141/100000),(856913/1000000)), ((150211/250000),(435827/500000)), ((225313/1000000),(271133/500000)), ((85167/500000),(433521/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(772581/1000000)), ((779609/1000000),1), ((120651/500000),(559483/1000000)), ((132607/1000000),(17151/40000)), ((389533/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(132607/1000000)⟩, ⟨1,11,true,(120651/500000)⟩, ⟨2,2,true,(576793/1000000)⟩, ⟨3,3,true,(17183/40000)⟩, ⟨4,0,false,(223443/500000)⟩, ⟨5,0,false,(55143/125000)⟩, ⟨5,5,true,(150211/250000)⟩, ⟨6,12,true,(132607/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((85167/500000),(55143/125000)), ((132607/1000000),(192837/500000)), ((576793/1000000),(856913/1000000)), ((17183/40000),(856913/1000000)), ((73783/125000),(856913/1000000)), ((625669/1000000),(435827/500000)), ((225313/1000000),(271133/500000)), ((85167/500000),(433521/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(772581/1000000)), ((22213/25000),1), ((120651/500000),(559483/1000000)), ((132607/1000000),(4953/12500)), ((217869/250000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(251083/500000)⟩, ⟨8,1,false,(485223/1000000)⟩, ⟨9,1,false,(192837/500000)⟩, ⟨9,10,true,(22213/25000)⟩, ⟨9,13,true,(217869/250000)⟩, ⟨10,12,false,(4953/12500)⟩, ⟨11,5,true,(625669/1000000)⟩, ⟨12,4,true,(73783/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((85167/500000),(55143/125000)), ((132607/1000000),(192837/500000)), ((576793/1000000),(848931/1000000)), ((503719/1000000),(856913/1000000)), ((73783/125000),(856913/1000000)), ((625669/1000000),(108681/125000)), ((225313/1000000),(271133/500000)), ((4277/25000),(409951/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(770833/1000000)), ((22213/25000),1), ((120651/500000),(277561/500000)), ((132607/1000000),(4953/12500)), ((217869/250000),1)]
def cutGroup2 : List Cut := [⟨13,2,false,(848931/1000000)⟩, ⟨13,3,true,(115263/250000)⟩, ⟨14,3,true,(503719/1000000)⟩, ⟨14,11,false,(277561/500000)⟩, ⟨15,5,false,(108681/125000)⟩, ⟨16,9,false,(770833/1000000)⟩, ⟨17,7,true,(4277/25000)⟩, ⟨18,7,false,(409951/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((85167/500000),(55143/125000)), ((132607/1000000),(192837/500000)), ((576793/1000000),(848931/1000000)), ((503719/1000000),(856913/1000000)), ((73783/125000),(856913/1000000)), ((625669/1000000),(108681/125000)), ((225607/1000000),(485859/1000000)), ((4277/25000),(409951/1000000)), ((526497/1000000),(190521/250000)), ((91381/200000),(185581/250000)), ((22213/25000),1), ((120651/500000),(277561/500000)), ((132607/1000000),(4953/12500)), ((217869/250000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(225607/1000000)⟩, ⟨20,8,false,(190521/250000)⟩, ⟨21,9,true,(91381/200000)⟩, ⟨22,8,true,(482097/1000000)⟩, ⟨23,8,true,(526497/1000000)⟩, ⟨24,6,false,(26377/50000)⟩, ⟨25,9,false,(185581/250000)⟩, ⟨26,6,false,(485859/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((257193/1000000),(55143/125000)), ((5321/40000),(192837/500000)), ((73783/125000),(848931/1000000)), ((503719/1000000),(848931/1000000)), ((73783/125000),(848931/1000000)), ((625669/1000000),(108681/125000)), ((225607/1000000),(485859/1000000)), ((4277/25000),(409951/1000000)), ((526497/1000000),(190521/250000)), ((457811/1000000),(185581/250000)), ((22213/25000),1), ((120651/500000),(277561/500000)), ((5321/40000),(4953/12500)), ((217869/250000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(73783/125000)⟩, ⟨27,4,false,(848931/1000000)⟩, ⟨28,12,true,(5321/40000)⟩, ⟨29,1,true,(5321/40000)⟩, ⟨30,0,true,(4277/25000)⟩, ⟨31,3,false,(848931/1000000)⟩, ⟨32,9,true,(457811/1000000)⟩, ⟨33,0,true,(257193/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((257193/1000000),(107401/250000)), ((151897/1000000),(359123/1000000)), ((9472/15625),(848931/1000000)), ((503719/1000000),(848931/1000000)), ((73783/125000),(848931/1000000)), ((687703/1000000),(108681/125000)), ((225607/1000000),(485859/1000000)), ((4277/25000),(409951/1000000)), ((526497/1000000),(190521/250000)), ((457811/1000000),(185581/250000)), ((22213/25000),1), ((141707/500000),(277561/500000)), ((151897/1000000),(4953/12500)), ((217869/250000),1)]
def cutGroup5 : List Cut := [⟨0,1,true,(151897/1000000)⟩, ⟨1,11,true,(141707/500000)⟩, ⟨2,2,true,(9472/15625)⟩, ⟨34,5,true,(628187/1000000)⟩, ⟨4,0,false,(107401/250000)⟩, ⟨5,5,true,(687703/1000000)⟩, ⟨6,12,true,(151897/1000000)⟩, ⟨9,1,false,(359123/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((257193/1000000),(107401/250000)), ((151897/1000000),(359123/1000000)), ((9472/15625),(835549/1000000)), ((11163/20000),(848931/1000000)), ((304777/500000),(848931/1000000)), ((687703/1000000),(108681/125000)), ((225607/1000000),(485859/1000000)), ((4277/25000),(409951/1000000)), ((526497/1000000),(190521/250000)), ((457811/1000000),(185581/250000)), ((90781/100000),1), ((141707/500000),(136847/250000)), ((151897/1000000),(33843/100000)), ((445649/500000),1)]
def cutGroup6 : List Cut := [⟨9,10,true,(90781/100000)⟩, ⟨9,13,true,(445649/500000)⟩, ⟨10,12,false,(33843/100000)⟩, ⟨12,4,true,(304777/500000)⟩, ⟨13,2,false,(835549/1000000)⟩, ⟨13,3,true,(519579/1000000)⟩, ⟨14,3,true,(11163/20000)⟩, ⟨14,11,false,(136847/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((257193/1000000),(107401/250000)), ((151897/1000000),(359123/1000000)), ((9472/15625),(835549/1000000)), ((11163/20000),(848931/1000000)), ((304777/500000),(848931/1000000)), ((687703/1000000),(99127/125000)), ((1239/5000),(485859/1000000)), ((25559/125000),(365599/1000000)), ((526497/1000000),(190521/250000)), ((457811/1000000),(185581/250000)), ((90781/100000),1), ((141707/500000),(489281/1000000)), ((166099/1000000),(33843/100000)), ((116291/125000),1)]
def cutGroup7 : List Cut := [⟨15,5,false,(99127/125000)⟩, ⟨15,11,false,(489281/1000000)⟩, ⟨15,12,true,(166099/1000000)⟩, ⟨15,13,true,(116291/125000)⟩, ⟨35,6,true,(241079/1000000)⟩, ⟨17,7,true,(25559/125000)⟩, ⟨18,7,false,(365599/1000000)⟩, ⟨19,6,true,(1239/5000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((257193/1000000),(107401/250000)), ((151897/1000000),(359123/1000000)), ((9472/15625),(835549/1000000)), ((11163/20000),(848931/1000000)), ((304777/500000),(848931/1000000)), ((687703/1000000),(99127/125000)), ((1239/5000),(445197/1000000)), ((104529/500000),(365599/1000000)), ((552491/1000000),(752483/1000000)), ((516469/1000000),(357121/500000)), ((90781/100000),1), ((141707/500000),(489281/1000000)), ((166099/1000000),(33843/100000)), ((116291/125000),1)]
def cutGroup8 : List Cut := [⟨20,8,false,(752483/1000000)⟩, ⟨36,9,false,(357121/500000)⟩, ⟨21,9,true,(472087/1000000)⟩, ⟨22,8,true,(527161/1000000)⟩, ⟨23,8,true,(552491/1000000)⟩, ⟨37,7,true,(104529/500000)⟩, ⟨38,9,true,(516469/1000000)⟩, ⟨26,6,false,(445197/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((257193/1000000),(107401/250000)), ((43391/250000),(359123/1000000)), ((622483/1000000),(163501/200000)), ((11163/20000),(99127/125000)), ((304777/500000),(163501/200000)), ((687703/1000000),(99127/125000)), ((1239/5000),(445197/1000000)), ((104529/500000),(365599/1000000)), ((552491/1000000),(752483/1000000)), ((516469/1000000),(357121/500000)), ((90781/100000),1), ((141707/500000),(489281/1000000)), ((43391/250000),(33843/100000)), ((116291/125000),1)]
def cutGroup9 : List Cut := [⟨39,3,false,(99127/125000)⟩, ⟨27,2,true,(304777/500000)⟩, ⟨27,4,false,(835549/1000000)⟩, ⟨40,2,false,(163501/200000)⟩, ⟨41,4,false,(163501/200000)⟩, ⟨28,12,true,(43391/250000)⟩, ⟨29,1,true,(43391/250000)⟩, ⟨42,2,true,(622483/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((306431/1000000),(181253/500000)), ((191127/1000000),(359123/1000000)), ((20227/31250),(163501/200000)), ((11163/20000),(99127/125000)), ((304777/500000),(163501/200000)), ((691687/1000000),(99127/125000)), ((1239/5000),(445197/1000000)), ((104529/500000),(365599/1000000)), ((552491/1000000),(752483/1000000)), ((516469/1000000),(357121/500000)), ((90781/100000),1), ((298577/1000000),(489281/1000000)), ((43391/250000),(33843/100000)), ((116291/125000),1)]
def cutGroup10 : List Cut := [⟨33,0,true,(306431/1000000)⟩, ⟨0,1,true,(191127/1000000)⟩, ⟨1,11,true,(298577/1000000)⟩, ⟨2,2,true,(158697/250000)⟩, ⟨34,0,false,(5097/12500)⟩, ⟨34,2,true,(20227/31250)⟩, ⟨34,5,true,(691687/1000000)⟩, ⟨5,0,false,(181253/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((306431/1000000),(181253/500000)), ((191127/1000000),(36853/125000)), ((20227/31250),(811909/1000000)), ((11163/20000),(99127/125000)), ((40549/62500),(163501/200000)), ((736941/1000000),(99127/125000)), ((1239/5000),(445197/1000000)), ((104529/500000),(365599/1000000)), ((552491/1000000),(752483/1000000)), ((516469/1000000),(357121/500000)), ((5919/6250),1), ((298577/1000000),(489281/1000000)), ((191127/1000000),(9037/31250)), ((467263/500000),1)]
def cutGroup11 : List Cut := [⟨5,5,true,(736941/1000000)⟩, ⟨6,12,true,(191127/1000000)⟩, ⟨9,1,false,(36853/125000)⟩, ⟨9,10,true,(5919/6250)⟩, ⟨9,13,true,(467263/500000)⟩, ⟨10,12,false,(9037/31250)⟩, ⟨12,4,true,(40549/62500)⟩, ⟨13,2,false,(811909/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((306431/1000000),(181253/500000)), ((191127/1000000),(36853/125000)), ((20227/31250),(811909/1000000)), ((59133/100000),(99127/125000)), ((40549/62500),(163501/200000)), ((736941/1000000),(751541/1000000)), ((290211/1000000),(445197/1000000)), ((104529/500000),(365599/1000000)), ((552491/1000000),(752483/1000000)), ((516469/1000000),(357121/500000)), ((960549/1000000),1), ((298577/1000000),(5226/15625)), ((265509/1000000),(9037/31250)), ((494811/500000),1)]
def cutGroup12 : List Cut := [⟨13,3,true,(56223/100000)⟩, ⟨14,3,true,(59133/100000)⟩, ⟨15,5,false,(751541/1000000)⟩, ⟨15,10,true,(960549/1000000)⟩, ⟨15,11,false,(5226/15625)⟩, ⟨15,12,true,(265509/1000000)⟩, ⟨15,13,true,(494811/500000)⟩, ⟨35,6,true,(290211/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((337969/1000000),(181253/500000)), ((191127/1000000),(36853/125000)), ((20227/31250),(811909/1000000)), ((59133/100000),(99127/125000)), ((40549/62500),(163501/200000)), ((736941/1000000),(751541/1000000)), ((290211/1000000),(217733/500000)), ((15247/62500),(32671/125000)), ((553171/1000000),(752483/1000000)), ((10393/20000),(689751/1000000)), ((960549/1000000),1), ((298577/1000000),(5226/15625)), ((265509/1000000),(9037/31250)), ((494811/500000),1)]
def cutGroup13 : List Cut := [⟨43,6,false,(217733/500000)⟩, ⟨43,7,true,(9699/40000)⟩, ⟨44,8,true,(553171/1000000)⟩, ⟨45,9,true,(10393/20000)⟩, ⟨16,9,false,(689751/1000000)⟩, ⟨17,7,true,(15247/62500)⟩, ⟨18,0,true,(337969/1000000)⟩, ⟨18,7,false,(32671/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((337969/1000000),(181253/500000)), ((191127/1000000),(54731/200000)), ((20227/31250),(811909/1000000)), ((59133/100000),(99127/125000)), ((40549/62500),(163501/200000)), ((736941/1000000),(751541/1000000)), ((4723/15625),(217733/500000)), ((15247/62500),(32671/125000)), ((623823/1000000),(331239/500000)), ((260861/500000),(310997/500000)), ((960549/1000000),1), ((298577/1000000),(5226/15625)), ((265509/1000000),(9037/31250)), ((494811/500000),1)]
def cutGroup14 : List Cut := [⟨19,6,true,(4723/15625)⟩, ⟨20,8,false,(722769/1000000)⟩, ⟨36,8,false,(331239/500000)⟩, ⟨36,9,false,(310997/500000)⟩, ⟨21,9,true,(260861/500000)⟩, ⟨22,8,true,(286639/500000)⟩, ⟨23,1,false,(54731/200000)⟩, ⟨23,8,true,(623823/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨46,6,false,(25831/62500)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor37.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor37 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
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
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  exact coordinate_false p hbox hs hstate114


end Stage0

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpppmpppm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpppmp
