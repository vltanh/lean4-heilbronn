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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmmm

/-! The scalar contradiction of the AB/EF route Rppmmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmmp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-889302219561/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-15227981645269/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((938375245859/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((37270298598397/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8300038895529/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht5 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (278308175933/500000000000)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3079326915889/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (5816450271287/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5816450271287/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52720221287/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52720221287/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (278308175933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((278308175933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6101507877911/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6101507877911/11000000000000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3079326915889/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3079326915889/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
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
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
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
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C77.terms (by
      have h := p.upper_area.1
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    signed_clause hs C80.terms (by
      have h := p.upper_area.2
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 45, 28], ⟨378, false, (342769/1000000)⟩⟩, ⟨.polynomial 1, [91, 74, 89, 81, 23], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [67, 62, 64, 63, 10], ⟨234, true, (54067/500000)⟩⟩, ⟨.polynomial 3, [0, 57, 68, 62, 15], ⟨239, true, (12323/100000)⟩⟩, ⟨.polynomial 4, [65, 56, 63, 59, 11], ⟨246, true, (6353/40000)⟩⟩, ⟨.polynomial 5, [70, 49, 67, 51, 8], ⟨235, true, (171769/1000000)⟩⟩, ⟨.polynomial 6, [95, 42, 82, 67, 24], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [89, 35, 80, 52, 11], ⟨57, true, (102443/500000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (102443/500000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨235, true, (171769/1000000)⟩, ⟨246, true, (6353/40000)⟩, ⟨239, true, (12323/100000)⟩, ⟨234, true, (54067/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨378, false, (342769/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 46, 80, 47, 27], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [59, 39, 55, 47, 11], ⟨359, true, (11843/100000)⟩⟩, ⟨.polynomial 10, [56, 38, 55, 41, 14], ⟨157, true, (29041/250000)⟩⟩, ⟨.polynomial 11, [72, 41, 65, 52, 21], ⟨149, true, (59389/500000)⟩⟩, ⟨.polynomial 12, [10, 56, 85, 74, 21], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 13, [72, 43, 67, 51, 14], ⟨259, true, (19549/200000)⟩⟩, ⟨.polynomial 14, [72, 91, 69, 93, 71, 92, 39], ⟨156, true, (113337/1000000)⟩⟩, ⟨.polynomial 15, [70, 89, 67, 93, 69, 92, 40], ⟨169, true, (112813/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (112813/1000000)⟩, ⟨156, true, (113337/1000000)⟩, ⟨259, true, (19549/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨149, true, (59389/500000)⟩, ⟨157, true, (29041/250000)⟩, ⟨359, true, (11843/100000)⟩, ⟨589, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 91, 44, 99, 60, 92, 35], ⟨378, true, (113337/1000000)⟩⟩, ⟨.polynomial 17, [62, 85, 45, 98, 61, 86, 16], ⟨56, true, (126163/1000000)⟩⟩, ⟨.polynomial 18, [47, 16, 70, 91, 4, 86, 33], ⟨256, true, (94961/1000000)⟩⟩, ⟨.polynomial 19, [65, 87, 4, 6, 62, 92, 35], ⟨356, true, (78239/500000)⟩⟩, ⟨.polynomial 20, [66, 13, 9, 17, 65, 81, 33], ⟨137, true, (93963/500000)⟩⟩, ⟨.polynomial 21, [65, 107, 94, 85, 8, 2, 43], ⟨268, true, (14411/125000)⟩⟩, ⟨.polynomial 22, [95, 74, 13, 108, 94, 0, 37], ⟨256, true, (97123/1000000)⟩⟩, ⟨.polynomial 23, [67, 107, 96, 19, 10, 9, 45], ⟨289, true, (3106/15625)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (3106/15625)⟩, ⟨256, true, (97123/1000000)⟩, ⟨268, true, (14411/125000)⟩, ⟨137, true, (93963/500000)⟩, ⟨356, true, (78239/500000)⟩, ⟨256, true, (94961/1000000)⟩, ⟨56, true, (126163/1000000)⟩, ⟨378, true, (113337/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 0, 92, 83, 99, 76, 47], ⟨468, true, (25377/200000)⟩⟩, ⟨.polynomial 25, [94, 1, 91, 77, 93, 76, 48], ⟨678, true, (95699/1000000)⟩⟩, ⟨.polynomial 26, [81, 73, 10, 23, 78, 75, 33], ⟨346, true, (138353/1000000)⟩⟩, ⟨.polynomial 27, [105, 72, 63, 109, 103, 73, 33], ⟨17, true, (196277/1000000)⟩⟩, ⟨.polynomial 28, [65, 73, 63, 74, 64, 8, 34], ⟨167, true, (144297/1000000)⟩⟩, ⟨.polynomial 29, [26, 18, 90, 74, 94, 69, 34], ⟨257, true, (11757/100000)⟩⟩, ⟨.polynomial 30, [91, 57, 18, 0, 84, 70, 41], ⟨157, true, (29793/250000)⟩⟩, ⟨.polynomial 31, [75, 102, 104, 74, 18, 16, 53], ⟨168, true, (5881/50000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (5881/50000)⟩, ⟨157, true, (29793/250000)⟩, ⟨257, true, (11757/100000)⟩, ⟨167, true, (144297/1000000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨346, true, (138353/1000000)⟩, ⟨678, true, (95699/1000000)⟩, ⟨468, true, (25377/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [29, 3, 81, 85, 97, 67, 44], ⟨367, true, (93817/1000000)⟩⟩, ⟨.polynomial 33, [89, 100, 106, 85, 31, 62, 57], ⟨689, true, (72529/500000)⟩⟩, ⟨.polynomial 34, [31, 18, 83, 86, 99, 68, 46], ⟨369, true, (149139/1000000)⟩⟩, ⟨.polynomial 35, [32, 61, 96, 77, 100, 67, 40], ⟨279, true, (114713/1000000)⟩⟩, ⟨.polynomial 36, [122, 113, 31], ⟨24, true, (13793/40000)⟩⟩, ⟨.polynomial 37, [118, 114, 10], ⟨34, true, (324353/1000000)⟩⟩, ⟨.polynomial 38, [119, 107, 5], ⟨37, true, (279817/1000000)⟩⟩, ⟨.polynomial 39, [120, 106, 4], ⟨39, true, (335139/1000000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (335139/1000000)⟩, ⟨37, true, (279817/1000000)⟩, ⟨34, true, (324353/1000000)⟩, ⟨24, true, (13793/40000)⟩, ⟨279, true, (114713/1000000)⟩, ⟨369, true, (149139/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨367, true, (93817/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨39, true, (335139/1000000)⟩, ⟨37, true, (279817/1000000)⟩, ⟨34, true, (324353/1000000)⟩, ⟨24, true, (13793/40000)⟩, ⟨279, true, (114713/1000000)⟩, ⟨369, true, (149139/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨168, true, (5881/50000)⟩, ⟨157, true, (29793/250000)⟩, ⟨257, true, (11757/100000)⟩, ⟨167, true, (144297/1000000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨678, true, (95699/1000000)⟩, ⟨468, true, (25377/200000)⟩, ⟨256, true, (97123/1000000)⟩, ⟨137, true, (93963/500000)⟩, ⟨56, true, (126163/1000000)⟩, ⟨378, true, (113337/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨259, true, (19549/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨149, true, (59389/500000)⟩, ⟨359, true, (11843/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨57, true, (102443/500000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨235, true, (171769/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (278308175933/500000000000)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 19, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 92, 93, 95, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 116, 117, 121, 122, 124, 125, 126, 127, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 11, 61], ⟨14, true, (382277/1000000)⟩⟩, ⟨.polynomial 41, [89, 82, 14], ⟨48, true, (62577/200000)⟩⟩, ⟨.polynomial 42, [26, 47, 57], ⟨78, false, (578609/1000000)⟩⟩, ⟨.polynomial 43, [85, 84, 15], ⟨78, true, (281699/1000000)⟩⟩, ⟨.polynomial 44, [85, 84, 10], ⟨89, true, (165529/500000)⟩⟩, ⟨.polynomial 45, [30, 9, 62], ⟨249, true, (163943/500000)⟩⟩, ⟨.polynomial 46, [81, 80, 16], ⟨127, true, (330297/1000000)⟩⟩, ⟨.polynomial 47, [82, 80, 25], ⟨129, true, (298813/1000000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (298813/1000000)⟩, ⟨127, true, (330297/1000000)⟩, ⟨249, true, (163943/500000)⟩, ⟨89, true, (165529/500000)⟩, ⟨78, true, (281699/1000000)⟩, ⟨78, false, (578609/1000000)⟩, ⟨48, true, (62577/200000)⟩, ⟨14, true, (382277/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [76, 25, 63], ⟨358, true, (299337/1000000)⟩⟩, ⟨.polynomial 49, [70, 69, 19], ⟨146, true, (330297/1000000)⟩⟩, ⟨.polynomial 50, [8, 63], ⟨248, true, (12731/125000)⟩⟩, ⟨.polynomial 51, [103, 8], ⟨28, true, (121197/1000000)⟩⟩, ⟨.polynomial 52, [11, 59], ⟨15, true, (31109/250000)⟩⟩, ⟨.polynomial 53, [6, 48], ⟨279, true, (18293/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 28, 30, 107, 97, 6, 70], ⟨169, true, (130631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 88, 95, 108, 105, 41, 37], ⟨356, true, (23309/125000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (23309/125000)⟩, ⟨169, true, (130631/1000000)⟩, ⟨279, true, (18293/125000)⟩, ⟨15, true, (31109/250000)⟩, ⟨28, true, (121197/1000000)⟩, ⟨248, true, (12731/125000)⟩, ⟨146, true, (330297/1000000)⟩, ⟨358, true, (299337/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 89, 96, 109, 17, 94, 82], ⟨367, true, (62161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 90, 97, 110, 41, 26, 71], ⟨567, true, (57939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 2, 34, 107, 16, 89, 81], ⟨468, true, (6989/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [68, 2, 101, 108, 6, 88, 27], ⟨156, true, (163223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [66, 81, 31, 107, 23, 96], ⟨247, true, (128303/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [67, 82, 32, 108, 23, 93], ⟨347, true, (23521/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 29, 103, 106, 117, 101, 99], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 90, 98, 0, 42, 45, 79], ⟨569, true, (97251/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (97251/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨347, true, (23521/250000)⟩, ⟨247, true, (128303/1000000)⟩, ⟨156, true, (163223/1000000)⟩, ⟨468, true, (6989/50000)⟩, ⟨567, true, (57939/500000)⟩, ⟨367, true, (62161/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [65, 88, 33, 3, 101, 95, 15], ⟨378, true, (131367/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 10, 98, 100, 101, 19], ⟨246, true, (41701/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 11, 99, 101, 53, 98, 96], ⟨346, true, (94887/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [62, 12, 100, 102, 67, 48], ⟨146, false, (285481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [62, 92, 96, 6, 5, 2, 42], ⟨267, true, (111757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [63, 93, 97, 7, 34, 88, 5], ⟨679, true, (135873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 91, 45, 8, 52, 92, 86], ⟨579, true, (47849/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, true⟩, [63, 86, 6, 99, 81, 79], ⟨37, false, (166519/250000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (166519/250000)⟩, ⟨579, true, (47849/500000)⟩, ⟨679, true, (135873/1000000)⟩, ⟨267, true, (111757/1000000)⟩, ⟨146, false, (285481/500000)⟩, ⟨346, true, (94887/500000)⟩, ⟨246, true, (41701/250000)⟩, ⟨378, true, (131367/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, false, (166519/250000)⟩, ⟨579, true, (47849/500000)⟩, ⟨679, true, (135873/1000000)⟩, ⟨267, true, (111757/1000000)⟩, ⟨146, false, (285481/500000)⟩, ⟨346, true, (94887/500000)⟩, ⟨378, true, (131367/1000000)⟩, ⟨569, true, (97251/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨156, true, (163223/1000000)⟩, ⟨468, true, (6989/50000)⟩, ⟨567, true, (57939/500000)⟩, ⟨367, true, (62161/500000)⟩, ⟨356, true, (23309/125000)⟩, ⟨169, true, (130631/1000000)⟩, ⟨279, true, (18293/125000)⟩, ⟨15, true, (31109/250000)⟩, ⟨28, true, (121197/1000000)⟩, ⟨248, true, (12731/125000)⟩, ⟨146, true, (330297/1000000)⟩, ⟨89, true, (165529/500000)⟩, ⟨78, true, (281699/1000000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨39, true, (335139/1000000)⟩, ⟨369, true, (149139/1000000)⟩, ⟨157, true, (29793/250000)⟩, ⟨167, true, (144297/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨57, true, (102443/500000)⟩, ⟨234, true, (54067/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 31, 32, 37, 40, 42, 52, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [35, 53, 6, 64, 27, 47], ⟨78, false, (274309/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [36, 54, 7, 65, 24, 78, 21], ⟨79, true, (177457/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 28, 59, 60, 32, 74, 10], ⟨237, true, (137241/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 29, 60, 61, 70, 8], ⟨347, true, (51079/500000)⟩⟩, ⟨.polynomial 54, [74, 42], ⟨249, true, (193803/500000)⟩⟩, ⟨.polynomial 55, [89, 79, 8], ⟨27, true, (297757/1000000)⟩⟩, ⟨.polynomial 56, [87, 86, 11], ⟨34, true, (187887/500000)⟩⟩, ⟨.polynomial 57, [88, 81, 19], ⟨37, true, (155161/500000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (155161/500000)⟩, ⟨34, true, (187887/500000)⟩, ⟨27, true, (297757/1000000)⟩, ⟨249, true, (193803/500000)⟩, ⟨347, true, (51079/500000)⟩, ⟨237, true, (137241/1000000)⟩, ⟨79, true, (177457/1000000)⟩, ⟨78, false, (274309/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 58, [88, 81, 18], ⟨48, true, (16289/50000)⟩⟩, ⟨.polynomial 59, [88, 7, 64], ⟨49, true, (363457/1000000)⟩⟩, ⟨.polynomial 60, [18, 79, 73], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 61, [80, 79, 25], ⟨129, true, (316631/1000000)⟩⟩, ⟨.polynomial 62, [8, 76, 73], ⟨345, true, (144079/500000)⟩⟩, ⟨.polynomial 0, [77, 19, 66], ⟨358, true, (317367/1000000)⟩⟩, ⟨.polynomial 63, [75, 71, 25], ⟨456, true, (150939/500000)⟩⟩, ⟨.polynomial 64, [72, 70, 17], ⟨469, true, (321873/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (321873/1000000)⟩, ⟨456, true, (150939/500000)⟩, ⟨358, true, (317367/1000000)⟩, ⟨345, true, (144079/500000)⟩, ⟨129, true, (316631/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨49, true, (363457/1000000)⟩, ⟨48, true, (16289/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 65, [45, 89, 94, 90, 15], ⟨56, true, (19047/125000)⟩⟩, ⟨.polynomial 2, [6, 35, 88, 87, 56], ⟨234, true, (2847/25000)⟩⟩, ⟨.polynomial 3, [0, 6, 7, 13, 61], ⟨239, true, (174677/1000000)⟩⟩, ⟨.polynomial 4, [89, 87, 14, 88, 57], ⟨246, true, (176553/1000000)⟩⟩, ⟨.polynomial 5, [9, 6, 91, 85, 54], ⟨235, true, (24731/125000)⟩⟩, ⟨.polynomial 66, [91, 78, 1, 79, 25], ⟨247, true, (70899/500000)⟩⟩, ⟨.polynomial 67, [38, 50, 100, 76, 53], ⟨59, true, (294/3125)⟩⟩, ⟨.polynomial 9, [10, 77, 88, 82, 56], ⟨359, true, (14993/125000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (14993/125000)⟩, ⟨59, true, (294/3125)⟩, ⟨247, true, (70899/500000)⟩, ⟨235, true, (24731/125000)⟩, ⟨246, true, (176553/1000000)⟩, ⟨239, true, (174677/1000000)⟩, ⟨234, true, (2847/25000)⟩, ⟨56, true, (19047/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [94, 78, 12, 86, 65], ⟨149, true, (62177/500000)⟩⟩, ⟨.polynomial 12, [42, 11, 103, 96, 65], ⟨38, true, (30681/250000)⟩⟩, ⟨.polynomial 13, [21, 80, 14, 85, 58], ⟨259, true, (123361/1000000)⟩⟩, ⟨.polynomial 15, [96, 17, 95, 49, 15, 107, 79], ⟨169, true, (35797/250000)⟩⟩, ⟨.polynomial 16, [92, 19, 81, 21, 14, 107, 76], ⟨378, true, (34333/250000)⟩⟩, ⟨.polynomial 68, [93, 19, 30, 22, 5, 108, 77], ⟨379, true, (117271/1000000)⟩⟩, ⟨.polynomial 18, [37, 47, 98, 108, 3, 103, 75], ⟨256, true, (100173/1000000)⟩⟩, ⟨.polynomial 69, [111, 19, 15, 116, 21, 100, 74], ⟨69, true, (13289/125000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (13289/125000)⟩, ⟨256, true, (100173/1000000)⟩, ⟨379, true, (117271/1000000)⟩, ⟨378, true, (34333/250000)⟩, ⟨169, true, (35797/250000)⟩, ⟨259, true, (123361/1000000)⟩, ⟨38, true, (30681/250000)⟩, ⟨149, true, (62177/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [18, 115, 110, 13, 6, 5, 81], ⟨289, true, (128301/500000)⟩⟩, ⟨.polynomial 24, [113, 0, 106, 28, 24, 101, 83], ⟨468, true, (162631/1000000)⟩⟩, ⟨.polynomial 25, [108, 1, 55, 102, 107, 49, 84], ⟨678, true, (114789/1000000)⟩⟩, ⟨.polynomial 27, [57, 99, 93, 117, 114, 100, 72], ⟨17, true, (4267/20000)⟩⟩, ⟨.polynomial 28, [55, 100, 93, 101, 94, 49, 73], ⟨167, true, (31547/200000)⟩⟩, ⟨.polynomial 29, [19, 62, 107, 101, 26, 98, 73], ⟨257, true, (3029/25000)⟩⟩, ⟨.polynomial 30, [108, 39, 13, 0, 26, 99, 80], ⟨157, true, (63279/500000)⟩⟩, ⟨.polynomial 70, [32, 92, 118, 25, 31, 99, 86], ⟨347, true, (106471/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (106471/1000000)⟩, ⟨157, true, (63279/500000)⟩, ⟨257, true, (3029/25000)⟩, ⟨167, true, (31547/200000)⟩, ⟨17, true, (4267/20000)⟩, ⟨678, true, (114789/1000000)⟩, ⟨468, true, (162631/1000000)⟩, ⟨289, true, (128301/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (106471/1000000)⟩, ⟨157, true, (63279/500000)⟩, ⟨257, true, (3029/25000)⟩, ⟨167, true, (31547/200000)⟩, ⟨17, true, (4267/20000)⟩, ⟨678, true, (114789/1000000)⟩, ⟨468, true, (162631/1000000)⟩, ⟨69, true, (13289/125000)⟩, ⟨256, true, (100173/1000000)⟩, ⟨379, true, (117271/1000000)⟩, ⟨378, true, (34333/250000)⟩, ⟨169, true, (35797/250000)⟩, ⟨259, true, (123361/1000000)⟩, ⟨38, true, (30681/250000)⟩, ⟨149, true, (62177/500000)⟩, ⟨359, true, (14993/125000)⟩, ⟨59, true, (294/3125)⟩, ⟨247, true, (70899/500000)⟩, ⟨235, true, (24731/125000)⟩, ⟨246, true, (176553/1000000)⟩, ⟨239, true, (174677/1000000)⟩, ⟨234, true, (2847/25000)⟩, ⟨56, true, (19047/125000)⟩, ⟨469, true, (321873/1000000)⟩, ⟨456, true, (150939/500000)⟩, ⟨358, true, (317367/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨37, true, (155161/500000)⟩, ⟨27, true, (297757/1000000)⟩, ⟨249, true, (193803/500000)⟩, ⟨237, true, (137241/1000000)⟩, ⟨78, false, (274309/500000)⟩, ⟨37, false, (166519/250000)⟩, ⟨579, true, (47849/500000)⟩, ⟨267, true, (111757/1000000)⟩, ⟨146, false, (285481/500000)⟩, ⟨569, true, (97251/1000000)⟩, ⟨156, true, (163223/1000000)⟩, ⟨369, true, (149139/1000000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 34, 35, 37, 39, 40, 41, 43, 44, 47, 49, 64, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [25, 82, 83, 70, 13, 37, 57], ⟨168, true, (32541/250000)⟩⟩, ⟨.polynomial 71, [26, 8, 84, 39, 14, 37, 58], ⟨689, true, (170197/1000000)⟩⟩, ⟨.polynomial 34, [23, 13, 76, 77, 28, 25, 53], ⟨369, true, (43977/250000)⟩⟩, ⟨.polynomial 72, [91, 10, 78], ⟨29, true, (36539/125000)⟩⟩, ⟨.polynomial 39, [90, 11, 1], ⟨39, true, (18761/50000)⟩⟩, ⟨.polynomial 40, [89, 9, 71], ⟨14, true, (7987/20000)⟩⟩, ⟨.polynomial 41, [91, 85, 12], ⟨48, true, (348631/1000000)⟩⟩, ⟨.polynomial 43, [87, 86, 12], ⟨78, true, (300789/1000000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (300789/1000000)⟩, ⟨48, true, (348631/1000000)⟩, ⟨14, true, (7987/20000)⟩, ⟨39, true, (18761/50000)⟩, ⟨29, true, (36539/125000)⟩, ⟨369, true, (43977/250000)⟩, ⟨689, true, (170197/1000000)⟩, ⟨168, true, (32541/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [87, 15, 6], ⟨89, true, (369509/1000000)⟩⟩, ⟨.polynomial 73, [17, 85, 46], ⟨125, true, (89099/250000)⟩⟩, ⟨.polynomial 46, [86, 44, 13], ⟨127, true, (90623/250000)⟩⟩, ⟨.polynomial 47, [87, 86, 22], ⟨129, true, (82297/250000)⟩⟩, ⟨.polynomial 74, [12, 83, 81], ⟨345, true, (292471/1000000)⟩⟩, ⟨.polynomial 75, [13, 22, 76], ⟨349, true, (158371/500000)⟩⟩, ⟨.polynomial 48, [85, 24, 75], ⟨358, true, (80833/250000)⟩⟩, ⟨.polynomial 49, [81, 80, 18], ⟨146, true, (68747/200000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (68747/200000)⟩, ⟨358, true, (80833/250000)⟩, ⟨349, true, (158371/500000)⟩, ⟨345, true, (292471/1000000)⟩, ⟨129, true, (82297/250000)⟩, ⟨127, true, (90623/250000)⟩, ⟨125, true, (89099/250000)⟩, ⟨89, true, (369509/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [9, 76], ⟨248, true, (113483/1000000)⟩⟩, ⟨.polynomial 51, [45, 48], ⟨28, true, (69037/500000)⟩⟩, ⟨.polynomial 52, [12, 74], ⟨15, true, (129993/1000000)⟩⟩, ⟨.polynomial 76, [43, 54], ⟨145, true, (8337/62500)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (54163/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [80, 29, 43, 109, 102, 9, 83], ⟨169, true, (72579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 97, 29, 110, 109, 40, 37], ⟨356, true, (193721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 98, 30, 111, 50, 53, 32], ⟨367, true, (76733/500000)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (76733/500000)⟩, ⟨356, true, (193721/1000000)⟩, ⟨169, true, (72579/500000)⟩, ⟨134, false, (54163/62500)⟩, ⟨145, true, (8337/62500)⟩, ⟨15, true, (129993/1000000)⟩, ⟨28, true, (69037/500000)⟩, ⟨248, true, (113483/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 99, 31, 112, 63, 26, 57], ⟨567, true, (29721/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [57, 1, 105, 111, 6, 97, 26], ⟨156, true, (2668/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [80, 25, 105, 108, 116, 52, 104], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [79, 96, 29, 44, 105, 100, 12], ⟨378, true, (70167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [79, 12, 104, 47, 40, 95, 90], ⟨569, true, (52453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 95, 18, 46, 41, 96, 91], ⟨579, true, (96221/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [76, 8, 105, 106, 51, 104, 16], ⟨346, true, (39961/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [77, 9, 106, 107, 82, 45], ⟨146, false, (570051/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, false, (570051/1000000)⟩, ⟨346, true, (39961/200000)⟩, ⟨579, true, (96221/1000000)⟩, ⟨569, true, (52453/500000)⟩, ⟨378, true, (70167/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨156, true, (2668/15625)⟩, ⟨567, true, (29721/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨146, false, (570051/1000000)⟩, ⟨346, true, (39961/200000)⟩, ⟨579, true, (96221/1000000)⟩, ⟨569, true, (52453/500000)⟩, ⟨378, true, (70167/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨156, true, (2668/15625)⟩, ⟨567, true, (29721/250000)⟩, ⟨367, true, (76733/500000)⟩, ⟨356, true, (193721/1000000)⟩, ⟨169, true, (72579/500000)⟩, ⟨134, false, (54163/62500)⟩, ⟨145, true, (8337/62500)⟩, ⟨15, true, (129993/1000000)⟩, ⟨28, true, (69037/500000)⟩, ⟨248, true, (113483/1000000)⟩, ⟨146, true, (68747/200000)⟩, ⟨345, true, (292471/1000000)⟩, ⟨125, true, (89099/250000)⟩, ⟨89, true, (369509/1000000)⟩, ⟨78, true, (300789/1000000)⟩, ⟨48, true, (348631/1000000)⟩, ⟨14, true, (7987/20000)⟩, ⟨39, true, (18761/50000)⟩, ⟨29, true, (36539/125000)⟩, ⟨369, true, (43977/250000)⟩, ⟨347, true, (106471/1000000)⟩, ⟨157, true, (63279/500000)⟩, ⟨167, true, (31547/200000)⟩, ⟨256, true, (100173/1000000)⟩, ⟨259, true, (123361/1000000)⟩, ⟨38, true, (30681/250000)⟩, ⟨59, true, (294/3125)⟩, ⟨246, true, (176553/1000000)⟩, ⟨239, true, (174677/1000000)⟩, ⟨234, true, (2847/25000)⟩, ⟨469, true, (321873/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨249, true, (193803/500000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 40, 44, 45, 48, 51, 52, 53, 55, 58, 61, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [46, 68, 70, 26, 37, 76, 18], ⟨127, true, (377077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [47, 69, 71, 27, 6, 34, 30], ⟨267, true, (2897/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [48, 70, 72, 28, 36, 40, 32], ⟨279, true, (87763/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [49, 71, 73, 29, 28, 39, 6], ⟨679, true, (152509/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [49, 64, 8, 74, 35, 59], ⟨78, false, (546593/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [50, 65, 9, 75, 28, 37, 24], ⟨79, true, (191969/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 34, 70, 71, 41, 43, 11], ⟨237, true, (14537/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 35, 71, 72, 83, 40], ⟨247, true, (17753/125000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (17753/125000)⟩, ⟨237, true, (14537/100000)⟩, ⟨79, true, (191969/1000000)⟩, ⟨78, false, (546593/1000000)⟩, ⟨679, true, (152509/1000000)⟩, ⟨279, true, (87763/500000)⟩, ⟨267, true, (2897/25000)⟩, ⟨127, true, (377077/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [94, 87, 6], ⟨27, true, (7547/25000)⟩⟩, ⟨.polynomial 56, [93, 92, 10], ⟨34, true, (77161/200000)⟩⟩, ⟨.polynomial 57, [94, 89, 18], ⟨37, true, (169733/500000)⟩⟩, ⟨.polynomial 59, [93, 5, 73], ⟨49, true, (377969/1000000)⟩⟩, ⟨.polynomial 60, [17, 87, 81], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 78, [5, 10, 75], ⟨249, true, (8211/20000)⟩⟩, ⟨.polynomial 61, [89, 88, 24], ⟨129, true, (165579/500000)⟩⟩, ⟨.polynomial 0, [85, 19, 75], ⟨358, true, (163167/500000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (163167/500000)⟩, ⟨129, true, (165579/500000)⟩, ⟨249, true, (8211/20000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨49, true, (377969/1000000)⟩, ⟨37, true, (169733/500000)⟩, ⟨34, true, (77161/200000)⟩, ⟨27, true, (7547/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [84, 80, 23], ⟨456, true, (76221/250000)⟩⟩, ⟨.polynomial 64, [81, 79, 13], ⟨469, true, (338509/1000000)⟩⟩, ⟨.polynomial 2, [5, 33, 95, 94, 66], ⟨234, true, (1851/15625)⟩⟩, ⟨.polynomial 3, [0, 4, 6, 5, 71], ⟨239, true, (18753/100000)⟩⟩, ⟨.polynomial 4, [96, 94, 6, 95, 67], ⟨246, true, (90149/500000)⟩⟩, ⟨.polynomial 5, [8, 5, 98, 92, 65], ⟨235, true, (40623/200000)⟩⟩, ⟨.polynomial 66, [98, 86, 1, 87, 22], ⟨247, true, (28527/200000)⟩⟩, ⟨.polynomial 8, [104, 89, 55, 90, 79], ⟨589, true, (106219/1000000)⟩⟩]
def state20 : List Endpoint := [⟨589, true, (106219/1000000)⟩, ⟨247, true, (28527/200000)⟩, ⟨235, true, (40623/200000)⟩, ⟨246, true, (90149/500000)⟩, ⟨239, true, (18753/100000)⟩, ⟨234, true, (1851/15625)⟩, ⟨469, true, (338509/1000000)⟩, ⟨456, true, (76221/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 67, [37, 0, 105, 85, 65], ⟨59, true, (2963/31250)⟩⟩, ⟨.polynomial 9, [42, 86, 96, 91, 68], ⟨359, true, (120657/1000000)⟩⟩, ⟨.polynomial 11, [102, 87, 11, 38, 76], ⟨149, true, (65217/500000)⟩⟩, ⟨.polynomial 12, [41, 11, 108, 104, 76], ⟨38, true, (6529/50000)⟩⟩, ⟨.polynomial 13, [14, 89, 13, 94, 70], ⟨259, true, (5197/40000)⟩⟩, ⟨.polynomial 15, [104, 17, 103, 51, 14, 112, 88], ⟨169, true, (149403/1000000)⟩⟩, ⟨.polynomial 16, [100, 51, 90, 20, 14, 112, 86], ⟨378, true, (142973/1000000)⟩⟩, ⟨.polynomial 68, [101, 19, 33, 21, 5, 113, 87], ⟨379, true, (60503/500000)⟩⟩]
def state21 : List Endpoint := [⟨379, true, (60503/500000)⟩, ⟨378, true, (142973/1000000)⟩, ⟨169, true, (149403/1000000)⟩, ⟨259, true, (5197/40000)⟩, ⟨38, true, (6529/50000)⟩, ⟨149, true, (65217/500000)⟩, ⟨359, true, (120657/1000000)⟩, ⟨59, true, (2963/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 18, [35, 46, 106, 113, 3, 110, 85], ⟨256, true, (25987/250000)⟩⟩, ⟨.polynomial 69, [116, 18, 15, 120, 21, 108, 85], ⟨69, true, (55579/500000)⟩⟩, ⟨.polynomial 23, [18, 58, 115, 14, 6, 5, 91], ⟨289, true, (276673/1000000)⟩⟩, ⟨.polynomial 24, [118, 0, 113, 21, 56, 109, 93], ⟨468, true, (86837/500000)⟩⟩, ⟨.polynomial 25, [115, 1, 56, 110, 114, 33, 94], ⟨678, true, (15781/125000)⟩⟩, ⟨.polynomial 27, [59, 107, 102, 122, 119, 108, 83], ⟨17, true, (54043/250000)⟩⟩, ⟨.polynomial 28, [54, 108, 102, 109, 103, 47, 84], ⟨167, true, (32231/200000)⟩⟩, ⟨.polynomial 29, [20, 66, 115, 109, 26, 107, 50], ⟨257, true, (124487/1000000)⟩⟩]
def state22 : List Endpoint := [⟨257, true, (124487/1000000)⟩, ⟨167, true, (32231/200000)⟩, ⟨17, true, (54043/250000)⟩, ⟨678, true, (15781/125000)⟩, ⟨468, true, (86837/500000)⟩, ⟨289, true, (276673/1000000)⟩, ⟨69, true, (55579/500000)⟩, ⟨256, true, (25987/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨257, true, (124487/1000000)⟩, ⟨167, true, (32231/200000)⟩, ⟨17, true, (54043/250000)⟩, ⟨678, true, (15781/125000)⟩, ⟨468, true, (86837/500000)⟩, ⟨69, true, (55579/500000)⟩, ⟨256, true, (25987/250000)⟩, ⟨379, true, (60503/500000)⟩, ⟨378, true, (142973/1000000)⟩, ⟨169, true, (149403/1000000)⟩, ⟨259, true, (5197/40000)⟩, ⟨38, true, (6529/50000)⟩, ⟨149, true, (65217/500000)⟩, ⟨359, true, (120657/1000000)⟩, ⟨59, true, (2963/31250)⟩, ⟨247, true, (28527/200000)⟩, ⟨235, true, (40623/200000)⟩, ⟨246, true, (90149/500000)⟩, ⟨239, true, (18753/100000)⟩, ⟨234, true, (1851/15625)⟩, ⟨469, true, (338509/1000000)⟩, ⟨456, true, (76221/250000)⟩, ⟨358, true, (163167/500000)⟩, ⟨129, true, (165579/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨37, true, (169733/500000)⟩, ⟨34, true, (77161/200000)⟩, ⟨27, true, (7547/25000)⟩, ⟨237, true, (14537/100000)⟩, ⟨78, false, (546593/1000000)⟩, ⟨279, true, (87763/500000)⟩, ⟨127, true, (377077/1000000)⟩, ⟨146, false, (570051/1000000)⟩, ⟨579, true, (96221/1000000)⟩, ⟨569, true, (52453/500000)⟩, ⟨156, true, (2668/15625)⟩, ⟨369, true, (43977/250000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 33, 35, 37, 39, 40, 42, 43, 46, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [74, 33, 12, 0, 23, 66, 49], ⟨157, true, (129849/1000000)⟩⟩, ⟨.polynomial 70, [27, 59, 81, 23, 26, 66, 54], ⟨347, true, (5579/50000)⟩⟩, ⟨.polynomial 31, [24, 80, 81, 69, 13, 37, 57], ⟨168, true, (1337/10000)⟩⟩, ⟨.polynomial 71, [25, 8, 82, 39, 14, 37, 58], ⟨689, true, (196297/1000000)⟩⟩, ⟨.polynomial 34, [23, 13, 75, 76, 28, 24, 54], ⟨369, true, (46081/250000)⟩⟩, ⟨.polynomial 72, [89, 10, 77], ⟨29, true, (148579/500000)⟩⟩, ⟨.polynomial 39, [88, 11, 1], ⟨39, true, (194241/500000)⟩⟩, ⟨.polynomial 40, [87, 9, 70], ⟨14, true, (100543/250000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (100543/250000)⟩, ⟨39, true, (194241/500000)⟩, ⟨29, true, (148579/500000)⟩, ⟨369, true, (46081/250000)⟩, ⟨689, true, (196297/1000000)⟩, ⟨168, true, (1337/10000)⟩, ⟨347, true, (5579/50000)⟩, ⟨157, true, (129849/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [89, 84, 12], ⟨48, true, (179837/500000)⟩⟩, ⟨.polynomial 43, [86, 85, 12], ⟨78, true, (39031/125000)⟩⟩, ⟨.polynomial 44, [86, 15, 6], ⟨89, true, (80091/200000)⟩⟩, ⟨.polynomial 45, [26, 41, 71], ⟨249, true, (411161/1000000)⟩⟩, ⟨.polynomial 73, [18, 85, 47], ⟨125, true, (3677/10000)⟩⟩, ⟨.polynomial 47, [86, 85, 22], ⟨129, true, (335403/1000000)⟩⟩, ⟨.polynomial 74, [12, 82, 80], ⟨345, true, (14879/50000)⟩⟩, ⟨.polynomial 75, [13, 22, 75], ⟨349, true, (162793/500000)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (162793/500000)⟩, ⟨345, true, (14879/50000)⟩, ⟨129, true, (335403/1000000)⟩, ⟨125, true, (3677/10000)⟩, ⟨249, true, (411161/1000000)⟩, ⟨89, true, (80091/200000)⟩, ⟨78, true, (39031/125000)⟩, ⟨48, true, (179837/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [84, 24, 74], ⟨358, true, (328973/1000000)⟩⟩, ⟨.polynomial 49, [80, 79, 18], ⟨146, true, (69431/200000)⟩⟩, ⟨.polynomial 50, [9, 75], ⟨248, true, (58539/500000)⟩⟩, ⟨.polynomial 51, [46, 48], ⟨28, true, (17573/125000)⟩⟩, ⟨.polynomial 52, [12, 74], ⟨15, true, (4091/31250)⟩⟩, ⟨.polynomial 76, [42, 53], ⟨145, true, (8437/62500)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (54063/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 95, 28, 107, 106, 39, 36], ⟨356, true, (195907/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (195907/1000000)⟩, ⟨134, false, (54063/62500)⟩, ⟨145, true, (8437/62500)⟩, ⟨15, true, (4091/31250)⟩, ⟨28, true, (17573/125000)⟩, ⟨248, true, (58539/500000)⟩, ⟨146, true, (69431/200000)⟩, ⟨358, true, (328973/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [80, 96, 29, 108, 49, 52, 31], ⟨367, true, (40629/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 97, 30, 109, 63, 25, 58], ⟨567, true, (15013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [63, 1, 103, 108, 5, 95, 25], ⟨156, true, (43263/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [79, 24, 103, 105, 113, 51, 102], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [78, 10, 101, 45, 38, 92, 87], ⟨569, true, (13453/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [79, 92, 60, 44, 39, 93, 88], ⟨579, true, (96917/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [75, 39, 102, 103, 104, 18], ⟨246, true, (90199/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [76, 40, 103, 104, 50, 102, 15], ⟨346, true, (12771/62500)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (12771/62500)⟩, ⟨246, true, (90199/500000)⟩, ⟨579, true, (96917/1000000)⟩, ⟨569, true, (13453/125000)⟩, ⟨236, true, (2979/25000)⟩, ⟨156, true, (43263/250000)⟩, ⟨567, true, (15013/125000)⟩, ⟨367, true, (40629/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [77, 41, 104, 105, 82, 44], ⟨146, false, (569059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [77, 99, 101, 31, 57, 107, 20], ⟨127, true, (381619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [78, 100, 102, 32, 6, 3, 40], ⟨267, true, (1191/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [79, 101, 103, 33, 53, 23, 45], ⟨279, true, (92969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [80, 102, 104, 34, 31, 56, 7], ⟨679, true, (15847/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [80, 95, 45, 105, 48, 90], ⟨78, false, (136303/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [81, 96, 46, 106, 31, 52, 27], ⟨79, true, (100111/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 40, 101, 102, 58, 63, 11], ⟨237, true, (149031/1000000)⟩⟩]
def state27 : List Endpoint := [⟨237, true, (149031/1000000)⟩, ⟨79, true, (100111/500000)⟩, ⟨78, false, (136303/250000)⟩, ⟨679, true, (15847/100000)⟩, ⟨279, true, (92969/500000)⟩, ⟨267, true, (1191/10000)⟩, ⟨127, true, (381619/1000000)⟩, ⟨146, false, (569059/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨237, true, (149031/1000000)⟩, ⟨79, true, (100111/500000)⟩, ⟨78, false, (136303/250000)⟩, ⟨679, true, (15847/100000)⟩, ⟨279, true, (92969/500000)⟩, ⟨267, true, (1191/10000)⟩, ⟨127, true, (381619/1000000)⟩, ⟨146, false, (569059/1000000)⟩, ⟨346, true, (12771/62500)⟩, ⟨246, true, (90199/500000)⟩, ⟨579, true, (96917/1000000)⟩, ⟨569, true, (13453/125000)⟩, ⟨236, true, (2979/25000)⟩, ⟨156, true, (43263/250000)⟩, ⟨567, true, (15013/125000)⟩, ⟨367, true, (40629/250000)⟩, ⟨356, true, (195907/1000000)⟩, ⟨134, false, (54063/62500)⟩, ⟨145, true, (8437/62500)⟩, ⟨15, true, (4091/31250)⟩, ⟨28, true, (17573/125000)⟩, ⟨248, true, (58539/500000)⟩, ⟨146, true, (69431/200000)⟩, ⟨358, true, (328973/1000000)⟩, ⟨345, true, (14879/50000)⟩, ⟨129, true, (335403/1000000)⟩, ⟨78, true, (39031/125000)⟩, ⟨48, true, (179837/500000)⟩, ⟨14, true, (100543/250000)⟩, ⟨29, true, (148579/500000)⟩, ⟨369, true, (46081/250000)⟩, ⟨157, true, (129849/1000000)⟩, ⟨167, true, (32231/200000)⟩, ⟨59, true, (2963/31250)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 31, 32, 34, 35, 39, 41, 54, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 32, 59, 60, 71, 9], ⟨247, true, (1429/10000)⟩⟩, ⟨.polynomial 55, [82, 75, 6], ⟨27, true, (3051/10000)⟩⟩, ⟨.polynomial 56, [81, 80, 10], ⟨34, true, (6099/15625)⟩⟩, ⟨.polynomial 57, [82, 77, 18], ⟨37, true, (87129/250000)⟩⟩, ⟨.polynomial 59, [81, 5, 61], ⟨49, true, (193111/500000)⟩⟩, ⟨.polynomial 60, [17, 75, 69], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 78, [5, 10, 63], ⟨249, true, (210919/500000)⟩⟩, ⟨.polynomial 63, [70, 66, 21], ⟨456, true, (38263/125000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (38263/125000)⟩, ⟨249, true, (210919/500000)⟩, ⟨123, true, (7629/25000)⟩, ⟨49, true, (193111/500000)⟩, ⟨37, true, (87129/250000)⟩, ⟨34, true, (6099/15625)⟩, ⟨27, true, (3051/10000)⟩, ⟨247, true, (1429/10000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [67, 65, 11], ⟨469, true, (34447/100000)⟩⟩, ⟨.polynomial 2, [3, 30, 81, 80, 52], ⟨234, true, (59911/500000)⟩⟩, ⟨.polynomial 3, [0, 35, 4, 3, 57], ⟨239, true, (96359/500000)⟩⟩, ⟨.polynomial 4, [82, 80, 4, 81, 53], ⟨246, true, (9107/50000)⟩⟩, ⟨.polynomial 5, [6, 35, 84, 78, 51], ⟨235, true, (6389/31250)⟩⟩, ⟨.polynomial 66, [84, 72, 1, 73, 20], ⟨247, true, (28637/200000)⟩⟩, ⟨.polynomial 8, [90, 75, 47, 76, 65], ⟨589, true, (53159/500000)⟩⟩, ⟨.polynomial 67, [34, 0, 91, 71, 51], ⟨59, true, (1899/20000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (1899/20000)⟩, ⟨589, true, (53159/500000)⟩, ⟨247, true, (28637/200000)⟩, ⟨235, true, (6389/31250)⟩, ⟨246, true, (9107/50000)⟩, ⟨239, true, (96359/500000)⟩, ⟨234, true, (59911/500000)⟩, ⟨469, true, (34447/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [40, 72, 82, 77, 54], ⟨359, true, (121501/1000000)⟩⟩, ⟨.polynomial 11, [88, 73, 42, 35, 62], ⟨149, true, (65879/500000)⟩⟩, ⟨.polynomial 12, [38, 41, 94, 90, 62], ⟨38, true, (65999/500000)⟩⟩, ⟨.polynomial 13, [12, 75, 44, 80, 56], ⟨259, true, (66323/500000)⟩⟩, ⟨.polynomial 15, [90, 15, 89, 48, 45, 98, 74], ⟨169, true, (37867/250000)⟩⟩, ⟨.polynomial 16, [86, 48, 76, 18, 44, 98, 72], ⟨378, true, (36357/250000)⟩⟩, ⟨.polynomial 68, [87, 17, 32, 19, 5, 99, 73], ⟨379, true, (61629/500000)⟩⟩, ⟨.polynomial 18, [34, 43, 92, 99, 3, 96, 71], ⟨256, true, (104973/1000000)⟩⟩]
def state30 : List Endpoint := [⟨256, true, (104973/1000000)⟩, ⟨379, true, (61629/500000)⟩, ⟨378, true, (36357/250000)⟩, ⟨169, true, (37867/250000)⟩, ⟨259, true, (66323/500000)⟩, ⟨38, true, (65999/500000)⟩, ⟨149, true, (65879/500000)⟩, ⟨359, true, (121501/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 69, [102, 49, 15, 106, 19, 94, 71], ⟨69, true, (113117/1000000)⟩⟩, ⟨.polynomial 23, [48, 54, 101, 14, 6, 5, 77], ⟨289, true, (2841/10000)⟩⟩, ⟨.polynomial 24, [104, 0, 99, 19, 53, 95, 79], ⟨468, true, (22333/125000)⟩⟩, ⟨.polynomial 25, [101, 1, 53, 96, 100, 31, 80], ⟨678, true, (3279/25000)⟩⟩, ⟨.polynomial 27, [56, 93, 88, 108, 105, 94, 69], ⟨17, true, (216639/1000000)⟩⟩, ⟨.polynomial 28, [51, 94, 88, 95, 89, 45, 70], ⟨167, true, (81041/500000)⟩⟩, ⟨.polynomial 29, [20, 61, 101, 95, 24, 93, 47], ⟨257, true, (125409/1000000)⟩⟩, ⟨.polynomial 30, [102, 41, 13, 0, 56, 94, 77], ⟨157, true, (131177/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (131177/1000000)⟩, ⟨257, true, (125409/1000000)⟩, ⟨167, true, (81041/500000)⟩, ⟨17, true, (216639/1000000)⟩, ⟨678, true, (3279/25000)⟩, ⟨468, true, (22333/125000)⟩, ⟨289, true, (2841/10000)⟩, ⟨69, true, (113117/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [29, 87, 109, 55, 28, 94, 82], ⟨347, true, (113301/1000000)⟩⟩, ⟨.polynomial 31, [56, 108, 109, 97, 14, 46, 85], ⟨168, true, (134603/1000000)⟩⟩, ⟨.polynomial 71, [57, 9, 110, 64, 15, 45, 86], ⟨689, true, (20461/100000)⟩⟩, ⟨.polynomial 34, [25, 14, 103, 104, 29, 26, 82], ⟨369, true, (187049/1000000)⟩⟩, ⟨.polynomial 72, [117, 11, 105], ⟨29, true, (299117/1000000)⟩⟩, ⟨.polynomial 39, [116, 12, 1], ⟨39, true, (196583/500000)⟩⟩, ⟨.polynomial 40, [115, 9, 98], ⟨14, true, (402639/1000000)⟩⟩, ⟨.polynomial 41, [117, 112, 12], ⟨48, true, (45583/125000)⟩⟩]
def state32 : List Endpoint := [⟨48, true, (45583/125000)⟩, ⟨14, true, (402639/1000000)⟩, ⟨39, true, (196583/500000)⟩, ⟨29, true, (299117/1000000)⟩, ⟨369, true, (187049/1000000)⟩, ⟨689, true, (20461/100000)⟩, ⟨168, true, (134603/1000000)⟩, ⟨347, true, (113301/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨48, true, (45583/125000)⟩, ⟨14, true, (402639/1000000)⟩, ⟨39, true, (196583/500000)⟩, ⟨29, true, (299117/1000000)⟩, ⟨369, true, (187049/1000000)⟩, ⟨689, true, (20461/100000)⟩, ⟨168, true, (134603/1000000)⟩, ⟨347, true, (113301/1000000)⟩, ⟨157, true, (131177/1000000)⟩, ⟨257, true, (125409/1000000)⟩, ⟨167, true, (81041/500000)⟩, ⟨678, true, (3279/25000)⟩, ⟨69, true, (113117/1000000)⟩, ⟨256, true, (104973/1000000)⟩, ⟨379, true, (61629/500000)⟩, ⟨378, true, (36357/250000)⟩, ⟨169, true, (37867/250000)⟩, ⟨259, true, (66323/500000)⟩, ⟨38, true, (65999/500000)⟩, ⟨149, true, (65879/500000)⟩, ⟨359, true, (121501/1000000)⟩, ⟨59, true, (1899/20000)⟩, ⟨247, true, (28637/200000)⟩, ⟨235, true, (6389/31250)⟩, ⟨246, true, (9107/50000)⟩, ⟨239, true, (96359/500000)⟩, ⟨234, true, (59911/500000)⟩, ⟨469, true, (34447/100000)⟩, ⟨456, true, (38263/125000)⟩, ⟨123, true, (7629/25000)⟩, ⟨37, true, (87129/250000)⟩, ⟨27, true, (3051/10000)⟩, ⟨237, true, (149031/1000000)⟩, ⟨78, false, (136303/250000)⟩, ⟨279, true, (92969/500000)⟩, ⟨127, true, (381619/1000000)⟩, ⟨146, false, (569059/1000000)⟩, ⟨579, true, (96917/1000000)⟩, ⟨156, true, (43263/250000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 40, 42, 44, 46, 47, 50, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [79, 78, 11], ⟨78, true, (7929/25000)⟩⟩, ⟨.polynomial 44, [79, 13, 6], ⟨89, true, (410727/1000000)⟩⟩, ⟨.polynomial 45, [24, 36, 64], ⟨249, true, (422123/1000000)⟩⟩, ⟨.polynomial 73, [16, 78, 41], ⟨125, true, (14841/40000)⟩⟩, ⟨.polynomial 47, [79, 78, 20], ⟨129, true, (84367/250000)⟩⟩, ⟨.polynomial 74, [12, 75, 73], ⟨345, true, (299301/1000000)⟩⟩, ⟨.polynomial 75, [13, 20, 68], ⟨349, true, (329559/1000000)⟩⟩, ⟨.polynomial 48, [77, 22, 67], ⟨358, true, (82857/250000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (82857/250000)⟩, ⟨349, true, (329559/1000000)⟩, ⟨345, true, (299301/1000000)⟩, ⟨129, true, (84367/250000)⟩, ⟨125, true, (14841/40000)⟩, ⟨249, true, (422123/1000000)⟩, ⟨89, true, (410727/1000000)⟩, ⟨78, true, (7929/25000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [73, 72, 18], ⟨146, true, (174041/500000)⟩⟩, ⟨.polynomial 50, [9, 68], ⟨248, true, (59351/500000)⟩⟩, ⟨.polynomial 51, [41, 43], ⟨28, true, (28499/200000)⟩⟩, ⟨.polynomial 52, [12, 67], ⟨15, true, (16383/125000)⟩⟩, ⟨.polynomial 76, [40, 48], ⟨145, true, (135829/1000000)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (864171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 88, 26, 100, 99, 37, 34], ⟨356, true, (197001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [73, 89, 27, 101, 45, 47, 29], ⟨367, true, (166281/1000000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (166281/1000000)⟩, ⟨356, true, (197001/1000000)⟩, ⟨134, false, (864171/1000000)⟩, ⟨145, true, (135829/1000000)⟩, ⟨15, true, (16383/125000)⟩, ⟨28, true, (28499/200000)⟩, ⟨248, true, (59351/500000)⟩, ⟨146, true, (174041/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 90, 28, 102, 56, 25, 53], ⟨567, true, (120829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [56, 1, 96, 101, 5, 88, 25], ⟨156, true, (173853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 24, 96, 98, 106, 47, 95], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 10, 94, 43, 36, 85, 80], ⟨569, true, (13593/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 85, 55, 42, 37, 86, 81], ⟨579, true, (48603/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [68, 37, 95, 96, 97, 18], ⟨246, true, (182187/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [69, 38, 96, 97, 48, 95, 15], ⟨346, true, (205899/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [70, 39, 97, 98, 75, 42], ⟨146, false, (568843/1000000)⟩⟩]
def state35 : List Endpoint := [⟨146, false, (568843/1000000)⟩, ⟨346, true, (205899/1000000)⟩, ⟨246, true, (182187/1000000)⟩, ⟨579, true, (48603/500000)⟩, ⟨569, true, (13593/125000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨156, true, (173853/1000000)⟩, ⟨567, true, (120829/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [70, 92, 94, 31, 53, 100, 20], ⟨127, true, (382703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [71, 93, 95, 32, 6, 3, 38], ⟨267, true, (120089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 94, 96, 33, 51, 23, 43], ⟨279, true, (190429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [73, 95, 97, 34, 31, 54, 7], ⟨679, true, (10041/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [73, 88, 43, 98, 46, 83], ⟨78, false, (272481/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [74, 89, 44, 99, 31, 50, 27], ⟨79, true, (202939/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 40, 94, 95, 56, 59, 11], ⟨237, true, (149781/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 41, 95, 96, 107, 9], ⟨247, true, (143247/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (143247/1000000)⟩, ⟨237, true, (149781/1000000)⟩, ⟨79, true, (202939/1000000)⟩, ⟨78, false, (272481/500000)⟩, ⟨679, true, (10041/62500)⟩, ⟨279, true, (190429/1000000)⟩, ⟨267, true, (120089/1000000)⟩, ⟨127, true, (382703/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨247, true, (143247/1000000)⟩, ⟨237, true, (149781/1000000)⟩, ⟨79, true, (202939/1000000)⟩, ⟨78, false, (272481/500000)⟩, ⟨679, true, (10041/62500)⟩, ⟨279, true, (190429/1000000)⟩, ⟨267, true, (120089/1000000)⟩, ⟨127, true, (382703/1000000)⟩, ⟨146, false, (568843/1000000)⟩, ⟨346, true, (205899/1000000)⟩, ⟨579, true, (48603/500000)⟩, ⟨569, true, (13593/125000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨156, true, (173853/1000000)⟩, ⟨567, true, (120829/1000000)⟩, ⟨367, true, (166281/1000000)⟩, ⟨356, true, (197001/1000000)⟩, ⟨134, false, (864171/1000000)⟩, ⟨145, true, (135829/1000000)⟩, ⟨15, true, (16383/125000)⟩, ⟨28, true, (28499/200000)⟩, ⟨248, true, (59351/500000)⟩, ⟨146, true, (174041/500000)⟩, ⟨358, true, (82857/250000)⟩, ⟨345, true, (299301/1000000)⟩, ⟨129, true, (84367/250000)⟩, ⟨78, true, (7929/25000)⟩, ⟨48, true, (45583/125000)⟩, ⟨14, true, (402639/1000000)⟩, ⟨29, true, (299117/1000000)⟩, ⟨369, true, (187049/1000000)⟩, ⟨157, true, (131177/1000000)⟩, ⟨59, true, (1899/20000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 32, 33, 35, 36, 40, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [80, 73, 6], ⟨27, true, (306089/1000000)⟩⟩, ⟨.polynomial 56, [79, 78, 10], ⟨34, true, (391899/1000000)⟩⟩, ⟨.polynomial 57, [80, 75, 17], ⟨37, true, (352281/1000000)⟩⟩, ⟨.polynomial 59, [79, 5, 59], ⟨49, true, (388939/1000000)⟩⟩, ⟨.polynomial 60, [16, 73, 67], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 78, [5, 10, 61], ⟨249, true, (106669/250000)⟩⟩, ⟨.polynomial 63, [68, 64, 20], ⟨456, true, (306829/1000000)⟩⟩, ⟨.polynomial 64, [65, 63, 11], ⟨469, true, (10833/31250)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (10833/31250)⟩, ⟨456, true, (306829/1000000)⟩, ⟨249, true, (106669/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨49, true, (388939/1000000)⟩, ⟨37, true, (352281/1000000)⟩, ⟨34, true, (391899/1000000)⟩, ⟨27, true, (306089/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 2, [3, 29, 79, 78, 50], ⟨234, true, (120421/1000000)⟩⟩, ⟨.polynomial 3, [0, 34, 4, 3, 55], ⟨239, true, (24367/125000)⟩⟩, ⟨.polynomial 4, [80, 78, 4, 79, 51], ⟨246, true, (18293/100000)⟩⟩, ⟨.polynomial 5, [6, 34, 82, 76, 49], ⟨235, true, (102777/500000)⟩⟩, ⟨.polynomial 66, [82, 70, 1, 71, 20], ⟨247, true, (143369/1000000)⟩⟩, ⟨.polynomial 8, [88, 73, 45, 74, 63], ⟨589, true, (3323/31250)⟩⟩, ⟨.polynomial 67, [33, 0, 89, 69, 49], ⟨59, true, (23743/250000)⟩⟩, ⟨.polynomial 9, [39, 70, 80, 75, 52], ⟨359, true, (60893/500000)⟩⟩]
def state38 : List Endpoint := [⟨359, true, (60893/500000)⟩, ⟨59, true, (23743/250000)⟩, ⟨589, true, (3323/31250)⟩, ⟨247, true, (143369/1000000)⟩, ⟨235, true, (102777/500000)⟩, ⟨246, true, (18293/100000)⟩, ⟨239, true, (24367/125000)⟩, ⟨234, true, (120421/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [86, 71, 41, 34, 60], ⟨149, true, (132431/1000000)⟩⟩, ⟨.polynomial 12, [37, 40, 92, 88, 60], ⟨38, true, (33291/250000)⟩⟩, ⟨.polynomial 13, [12, 73, 43, 78, 54], ⟨259, true, (26771/200000)⟩⟩, ⟨.polynomial 15, [88, 15, 87, 47, 44, 96, 72], ⟨169, true, (6087/40000)⟩⟩, ⟨.polynomial 16, [84, 47, 74, 18, 43, 96, 70], ⟨378, true, (73321/500000)⟩⟩, ⟨.polynomial 68, [85, 17, 31, 19, 5, 97, 71], ⟨379, true, (62023/500000)⟩⟩, ⟨.polynomial 18, [33, 42, 90, 97, 3, 94, 69], ⟨256, true, (52759/500000)⟩⟩, ⟨.polynomial 69, [100, 48, 15, 104, 19, 92, 69], ⟨69, true, (1779/15625)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (1779/15625)⟩, ⟨256, true, (52759/500000)⟩, ⟨379, true, (62023/500000)⟩, ⟨378, true, (73321/500000)⟩, ⟨169, true, (6087/40000)⟩, ⟨259, true, (26771/200000)⟩, ⟨38, true, (33291/250000)⟩, ⟨149, true, (132431/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [47, 53, 99, 14, 6, 5, 75], ⟨289, true, (287789/1000000)⟩⟩, ⟨.polynomial 24, [102, 0, 97, 19, 52, 93, 77], ⟨468, true, (18093/100000)⟩⟩, ⟨.polynomial 25, [99, 1, 52, 94, 98, 31, 78], ⟨678, true, (26671/200000)⟩⟩, ⟨.polynomial 27, [55, 91, 86, 106, 103, 92, 67], ⟨17, true, (54179/250000)⟩⟩, ⟨.polynomial 28, [50, 92, 86, 93, 87, 44, 68], ⟨167, true, (10151/62500)⟩⟩, ⟨.polynomial 29, [20, 60, 99, 93, 24, 91, 46], ⟨257, true, (125811/1000000)⟩⟩, ⟨.polynomial 30, [100, 40, 13, 0, 55, 92, 75], ⟨157, true, (65891/500000)⟩⟩, ⟨.polynomial 70, [29, 85, 107, 54, 28, 92, 80], ⟨347, true, (57063/500000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (57063/500000)⟩, ⟨157, true, (65891/500000)⟩, ⟨257, true, (125811/1000000)⟩, ⟨167, true, (10151/62500)⟩, ⟨17, true, (54179/250000)⟩, ⟨678, true, (26671/200000)⟩, ⟨468, true, (18093/100000)⟩, ⟨289, true, (287789/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [55, 106, 107, 95, 14, 45, 83], ⟨168, true, (27043/200000)⟩⟩, ⟨.polynomial 71, [56, 9, 108, 63, 15, 44, 84], ⟨689, true, (207677/1000000)⟩⟩, ⟨.polynomial 34, [25, 14, 101, 102, 29, 26, 80], ⟨369, true, (188027/1000000)⟩⟩, ⟨.polynomial 72, [115, 11, 103], ⟨29, true, (18741/62500)⟩⟩, ⟨.polynomial 39, [114, 12, 1], ⟨39, true, (394883/1000000)⟩⟩, ⟨.polynomial 40, [113, 9, 96], ⟨14, true, (100679/250000)⟩⟩, ⟨.polynomial 41, [115, 110, 12], ⟨48, true, (36693/100000)⟩⟩, ⟨.polynomial 43, [112, 111, 12], ⟨78, true, (63871/200000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (63871/200000)⟩, ⟨48, true, (36693/100000)⟩, ⟨14, true, (100679/250000)⟩, ⟨39, true, (394883/1000000)⟩, ⟨29, true, (18741/62500)⟩, ⟨369, true, (188027/1000000)⟩, ⟨689, true, (207677/1000000)⟩, ⟨168, true, (27043/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (63871/200000)⟩, ⟨48, true, (36693/100000)⟩, ⟨14, true, (100679/250000)⟩, ⟨39, true, (394883/1000000)⟩, ⟨29, true, (18741/62500)⟩, ⟨369, true, (188027/1000000)⟩, ⟨689, true, (207677/1000000)⟩, ⟨168, true, (27043/200000)⟩, ⟨347, true, (57063/500000)⟩, ⟨157, true, (65891/500000)⟩, ⟨257, true, (125811/1000000)⟩, ⟨167, true, (10151/62500)⟩, ⟨69, true, (1779/15625)⟩, ⟨256, true, (52759/500000)⟩, ⟨379, true, (62023/500000)⟩, ⟨378, true, (73321/500000)⟩, ⟨169, true, (6087/40000)⟩, ⟨259, true, (26771/200000)⟩, ⟨38, true, (33291/250000)⟩, ⟨149, true, (132431/1000000)⟩, ⟨359, true, (60893/500000)⟩, ⟨59, true, (23743/250000)⟩, ⟨247, true, (143369/1000000)⟩, ⟨235, true, (102777/500000)⟩, ⟨246, true, (18293/100000)⟩, ⟨239, true, (24367/125000)⟩, ⟨234, true, (120421/1000000)⟩, ⟨469, true, (10833/31250)⟩, ⟨456, true, (306829/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨37, true, (352281/1000000)⟩, ⟨27, true, (306089/1000000)⟩, ⟨237, true, (149781/1000000)⟩, ⟨78, false, (272481/500000)⟩, ⟨279, true, (190429/1000000)⟩, ⟨127, true, (382703/1000000)⟩, ⟨146, false, (568843/1000000)⟩, ⟨579, true, (48603/500000)⟩, ⟨156, true, (173853/1000000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 41, 43, 45, 47, 48, 50, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [78, 12, 6], ⟨89, true, (414533/1000000)⟩⟩, ⟨.polynomial 45, [23, 35, 63], ⟨249, true, (213399/500000)⟩⟩, ⟨.polynomial 73, [15, 77, 40], ⟨125, true, (372371/1000000)⟩⟩, ⟨.polynomial 47, [78, 77, 19], ⟨129, true, (13527/40000)⟩⟩, ⟨.polynomial 74, [12, 74, 72], ⟨345, true, (150063/500000)⟩⟩, ⟨.polynomial 75, [13, 19, 67], ⟨349, true, (82793/250000)⟩⟩, ⟨.polynomial 48, [76, 21, 66], ⟨358, true, (166321/500000)⟩⟩, ⟨.polynomial 49, [72, 71, 18], ⟨146, true, (5444/15625)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (5444/15625)⟩, ⟨358, true, (166321/500000)⟩, ⟨349, true, (82793/250000)⟩, ⟨345, true, (150063/500000)⟩, ⟨129, true, (13527/40000)⟩, ⟨125, true, (372371/1000000)⟩, ⟨249, true, (213399/500000)⟩, ⟨89, true, (414533/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [9, 67], ⟨248, true, (1493/12500)⟩⟩, ⟨.polynomial 51, [40, 42], ⟨28, true, (17879/125000)⟩⟩, ⟨.polynomial 52, [12, 66], ⟨15, true, (131089/1000000)⟩⟩, ⟨.polynomial 76, [39, 47], ⟨145, true, (27243/200000)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (172757/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 87, 25, 99, 98, 36, 33], ⟨356, true, (197517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [72, 88, 26, 100, 44, 46, 28], ⟨367, true, (33519/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 89, 27, 101, 55, 25, 52], ⟨567, true, (121131/1000000)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (121131/1000000)⟩, ⟨367, true, (33519/200000)⟩, ⟨356, true, (197517/1000000)⟩, ⟨134, false, (172757/200000)⟩, ⟨145, true, (27243/200000)⟩, ⟨15, true, (131089/1000000)⟩, ⟨28, true, (17879/125000)⟩, ⟨248, true, (1493/12500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [55, 1, 95, 100, 5, 87, 25], ⟨156, true, (43489/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 24, 95, 97, 105, 46, 94], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [70, 10, 93, 42, 35, 84, 79], ⟨569, true, (2731/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [71, 84, 54, 41, 36, 85, 80], ⟨579, true, (48667/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [67, 36, 94, 95, 96, 18], ⟨246, true, (3659/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [68, 37, 95, 96, 47, 94, 15], ⟨346, true, (103283/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [69, 38, 96, 97, 74, 41], ⟨146, false, (568733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [69, 91, 93, 31, 52, 99, 20], ⟨127, true, (3831/10000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (3831/10000)⟩, ⟨146, false, (568733/1000000)⟩, ⟨346, true, (103283/500000)⟩, ⟨246, true, (3659/20000)⟩, ⟨579, true, (48667/500000)⟩, ⟨569, true, (2731/25000)⟩, ⟨236, true, (14901/125000)⟩, ⟨156, true, (43489/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 92, 94, 32, 6, 3, 37], ⟨267, true, (120581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [71, 93, 95, 33, 50, 23, 42], ⟨279, true, (96189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [72, 94, 96, 34, 31, 53, 7], ⟨679, true, (161511/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [72, 87, 42, 97, 45, 82], ⟨78, false, (544757/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [73, 88, 43, 98, 31, 49, 27], ⟨79, true, (8157/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 40, 93, 94, 55, 58, 11], ⟨237, true, (9373/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 41, 94, 95, 106, 9], ⟨247, true, (717/5000)⟩⟩, ⟨.polynomial 55, [117, 110, 6], ⟨27, true, (306581/1000000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (306581/1000000)⟩, ⟨247, true, (717/5000)⟩, ⟨237, true, (9373/62500)⟩, ⟨79, true, (8157/40000)⟩, ⟨78, false, (544757/1000000)⟩, ⟨679, true, (161511/1000000)⟩, ⟨279, true, (96189/500000)⟩, ⟨267, true, (120581/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨27, true, (306581/1000000)⟩, ⟨247, true, (717/5000)⟩, ⟨237, true, (9373/62500)⟩, ⟨79, true, (8157/40000)⟩, ⟨78, false, (544757/1000000)⟩, ⟨679, true, (161511/1000000)⟩, ⟨279, true, (96189/500000)⟩, ⟨127, true, (3831/10000)⟩, ⟨146, false, (568733/1000000)⟩, ⟨346, true, (103283/500000)⟩, ⟨579, true, (48667/500000)⟩, ⟨569, true, (2731/25000)⟩, ⟨236, true, (14901/125000)⟩, ⟨156, true, (43489/250000)⟩, ⟨567, true, (121131/1000000)⟩, ⟨367, true, (33519/200000)⟩, ⟨356, true, (197517/1000000)⟩, ⟨134, false, (172757/200000)⟩, ⟨145, true, (27243/200000)⟩, ⟨15, true, (131089/1000000)⟩, ⟨28, true, (17879/125000)⟩, ⟨248, true, (1493/12500)⟩, ⟨146, true, (5444/15625)⟩, ⟨358, true, (166321/500000)⟩, ⟨345, true, (150063/500000)⟩, ⟨129, true, (13527/40000)⟩, ⟨78, true, (63871/200000)⟩, ⟨48, true, (36693/100000)⟩, ⟨14, true, (100679/250000)⟩, ⟨29, true, (18741/62500)⟩, ⟨369, true, (188027/1000000)⟩, ⟨157, true, (65891/500000)⟩, ⟨59, true, (23743/250000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 33, 34, 36, 37, 41, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [78, 77, 9], ⟨34, true, (196283/500000)⟩⟩, ⟨.polynomial 57, [79, 74, 16], ⟨37, true, (70719/200000)⟩⟩, ⟨.polynomial 59, [78, 5, 58], ⟨49, true, (15597/40000)⟩⟩, ⟨.polynomial 60, [15, 72, 66], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 78, [5, 10, 60], ⟨249, true, (214389/500000)⟩⟩, ⟨.polynomial 63, [67, 63, 19], ⟨456, true, (307131/1000000)⟩⟩, ⟨.polynomial 64, [64, 62, 11], ⟨469, true, (347511/1000000)⟩⟩, ⟨.polynomial 2, [3, 28, 78, 77, 49], ⟨234, true, (12069/100000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (12069/100000)⟩, ⟨469, true, (347511/1000000)⟩, ⟨456, true, (307131/1000000)⟩, ⟨249, true, (214389/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨49, true, (15597/40000)⟩, ⟨37, true, (70719/200000)⟩, ⟨34, true, (196283/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [0, 33, 4, 3, 54], ⟨239, true, (6121/31250)⟩⟩, ⟨.polynomial 4, [79, 77, 4, 78, 50], ⟨246, true, (183273/1000000)⟩⟩, ⟨.polynomial 5, [6, 33, 81, 75, 48], ⟨235, true, (206093/1000000)⟩⟩, ⟨.polynomial 66, [81, 69, 1, 70, 19], ⟨247, true, (35863/250000)⟩⟩, ⟨.polynomial 8, [87, 72, 44, 73, 62], ⟨589, true, (106339/1000000)⟩⟩, ⟨.polynomial 67, [32, 0, 88, 68, 48], ⟨59, true, (1484/15625)⟩⟩, ⟨.polynomial 9, [38, 69, 79, 74, 51], ⟨359, true, (60961/500000)⟩⟩, ⟨.polynomial 11, [85, 70, 40, 33, 59], ⟨149, true, (132703/1000000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (132703/1000000)⟩, ⟨359, true, (60961/500000)⟩, ⟨59, true, (1484/15625)⟩, ⟨589, true, (106339/1000000)⟩, ⟨247, true, (35863/250000)⟩, ⟨235, true, (206093/1000000)⟩, ⟨246, true, (183273/1000000)⟩, ⟨239, true, (6121/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 12, [36, 39, 91, 87, 59], ⟨38, true, (133583/1000000)⟩⟩, ⟨.polynomial 13, [12, 72, 42, 77, 53], ⟨259, true, (134347/1000000)⟩⟩, ⟨.polynomial 15, [87, 15, 86, 46, 43, 95, 71], ⟨169, true, (76207/500000)⟩⟩, ⟨.polynomial 16, [83, 46, 73, 18, 42, 95, 69], ⟨378, true, (147201/1000000)⟩⟩, ⟨.polynomial 68, [84, 17, 30, 19, 5, 96, 70], ⟨379, true, (31091/250000)⟩⟩, ⟨.polynomial 18, [32, 41, 89, 96, 3, 93, 68], ⟨256, true, (105717/1000000)⟩⟩, ⟨.polynomial 69, [99, 47, 15, 103, 19, 91, 68], ⟨69, true, (114127/1000000)⟩⟩, ⟨.polynomial 23, [46, 52, 98, 14, 6, 5, 74], ⟨289, true, (72341/250000)⟩⟩]
def state48 : List Endpoint := [⟨289, true, (72341/250000)⟩, ⟨69, true, (114127/1000000)⟩, ⟨256, true, (105717/1000000)⟩, ⟨379, true, (31091/250000)⟩, ⟨378, true, (147201/1000000)⟩, ⟨169, true, (76207/500000)⟩, ⟨259, true, (134347/1000000)⟩, ⟨38, true, (133583/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 24, [101, 0, 96, 19, 51, 92, 76], ⟨468, true, (90963/500000)⟩⟩, ⟨.polynomial 25, [98, 1, 51, 93, 97, 31, 77], ⟨678, true, (67157/500000)⟩⟩, ⟨.polynomial 27, [54, 90, 85, 105, 102, 91, 66], ⟨17, true, (216729/1000000)⟩⟩, ⟨.polynomial 28, [49, 91, 85, 92, 86, 43, 67], ⟨167, true, (40639/250000)⟩⟩, ⟨.polynomial 29, [20, 59, 98, 92, 24, 90, 45], ⟨257, true, (125993/1000000)⟩⟩, ⟨.polynomial 30, [99, 39, 13, 0, 54, 91, 74], ⟨157, true, (5281/40000)⟩⟩, ⟨.polynomial 70, [29, 84, 106, 53, 28, 91, 79], ⟨347, true, (22893/200000)⟩⟩, ⟨.polynomial 31, [54, 105, 106, 94, 14, 44, 82], ⟨168, true, (135443/1000000)⟩⟩]
def state49 : List Endpoint := [⟨168, true, (135443/1000000)⟩, ⟨347, true, (22893/200000)⟩, ⟨157, true, (5281/40000)⟩, ⟨257, true, (125993/1000000)⟩, ⟨167, true, (40639/250000)⟩, ⟨17, true, (216729/1000000)⟩, ⟨678, true, (67157/500000)⟩, ⟨468, true, (90963/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [55, 9, 107, 62, 15, 43, 83], ⟨689, true, (208839/1000000)⟩⟩, ⟨.polynomial 34, [25, 14, 100, 101, 29, 26, 79], ⟨369, true, (188407/1000000)⟩⟩, ⟨.polynomial 72, [114, 11, 102], ⟨29, true, (300127/1000000)⟩⟩, ⟨.polynomial 39, [113, 12, 1], ⟨39, true, (197767/500000)⟩⟩, ⟨.polynomial 40, [112, 9, 95], ⟨14, true, (402729/1000000)⟩⟩, ⟨.polynomial 41, [114, 109, 12], ⟨48, true, (183963/500000)⟩⟩, ⟨.polynomial 43, [111, 110, 12], ⟨78, true, (160157/500000)⟩⟩, ⟨.polynomial 44, [111, 16, 6], ⟨89, true, (207983/500000)⟩⟩]
def state50 : List Endpoint := [⟨89, true, (207983/500000)⟩, ⟨78, true, (160157/500000)⟩, ⟨48, true, (183963/500000)⟩, ⟨14, true, (402729/1000000)⟩, ⟨39, true, (197767/500000)⟩, ⟨29, true, (300127/1000000)⟩, ⟨369, true, (188407/1000000)⟩, ⟨689, true, (208839/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨89, true, (207983/500000)⟩, ⟨78, true, (160157/500000)⟩, ⟨48, true, (183963/500000)⟩, ⟨14, true, (402729/1000000)⟩, ⟨39, true, (197767/500000)⟩, ⟨29, true, (300127/1000000)⟩, ⟨369, true, (188407/1000000)⟩, ⟨168, true, (135443/1000000)⟩, ⟨347, true, (22893/200000)⟩, ⟨157, true, (5281/40000)⟩, ⟨257, true, (125993/1000000)⟩, ⟨167, true, (40639/250000)⟩, ⟨69, true, (114127/1000000)⟩, ⟨256, true, (105717/1000000)⟩, ⟨379, true, (31091/250000)⟩, ⟨378, true, (147201/1000000)⟩, ⟨169, true, (76207/500000)⟩, ⟨259, true, (134347/1000000)⟩, ⟨38, true, (133583/1000000)⟩, ⟨149, true, (132703/1000000)⟩, ⟨359, true, (60961/500000)⟩, ⟨59, true, (1484/15625)⟩, ⟨247, true, (35863/250000)⟩, ⟨235, true, (206093/1000000)⟩, ⟨246, true, (183273/1000000)⟩, ⟨239, true, (6121/31250)⟩, ⟨234, true, (12069/100000)⟩, ⟨469, true, (347511/1000000)⟩, ⟨456, true, (307131/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨37, true, (70719/200000)⟩, ⟨27, true, (306581/1000000)⟩, ⟨237, true, (9373/62500)⟩, ⟨78, false, (544757/1000000)⟩, ⟨279, true, (96189/500000)⟩, ⟨127, true, (3831/10000)⟩, ⟨146, false, (568733/1000000)⟩, ⟨579, true, (48667/500000)⟩, ⟨156, true, (43489/250000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 38, 40, 42, 44, 46, 47, 48, 50, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [22, 34, 62], ⟨249, true, (42883/100000)⟩⟩, ⟨.polynomial 73, [14, 76, 39], ⟨125, true, (372673/1000000)⟩⟩, ⟨.polynomial 47, [77, 76, 18], ⟨129, true, (169207/500000)⟩⟩, ⟨.polynomial 74, [11, 73, 71], ⟨345, true, (60093/200000)⟩⟩, ⟨.polynomial 75, [12, 18, 66], ⟨349, true, (331829/1000000)⟩⟩, ⟨.polynomial 48, [75, 20, 65], ⟨358, true, (333201/1000000)⟩⟩, ⟨.polynomial 49, [71, 70, 17], ⟨146, true, (87139/250000)⟩⟩, ⟨.polynomial 50, [9, 66], ⟨248, true, (29941/250000)⟩⟩]
def state51 : List Endpoint := [⟨248, true, (29941/250000)⟩, ⟨146, true, (87139/250000)⟩, ⟨358, true, (333201/1000000)⟩, ⟨349, true, (331829/1000000)⟩, ⟨345, true, (60093/200000)⟩, ⟨129, true, (169207/500000)⟩, ⟨125, true, (372673/1000000)⟩, ⟨249, true, (42883/100000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [39, 41], ⟨28, true, (143323/1000000)⟩⟩, ⟨.polynomial 52, [12, 65], ⟨15, true, (131093/1000000)⟩⟩, ⟨.polynomial 76, [38, 46], ⟨145, true, (68191/500000)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (431809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 86, 24, 98, 97, 35, 32], ⟨356, true, (98877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [71, 87, 25, 99, 43, 45, 27], ⟨367, true, (33613/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 88, 26, 100, 54, 24, 51], ⟨567, true, (121263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [54, 1, 94, 99, 5, 86, 24], ⟨156, true, (173993/1000000)⟩⟩]
def state52 : List Endpoint := [⟨156, true, (173993/1000000)⟩, ⟨567, true, (121263/1000000)⟩, ⟨367, true, (33613/200000)⟩, ⟨356, true, (98877/500000)⟩, ⟨134, false, (431809/500000)⟩, ⟨145, true, (68191/500000)⟩, ⟨15, true, (131093/1000000)⟩, ⟨28, true, (143323/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 23, 94, 96, 104, 45, 93], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 10, 92, 41, 34, 83, 78], ⟨569, true, (54721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 83, 53, 40, 35, 84, 79], ⟨579, true, (97387/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 35, 93, 94, 95, 18], ⟨246, true, (91641/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 36, 94, 95, 46, 93, 15], ⟨346, true, (103427/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [68, 37, 95, 96, 73, 40], ⟨146, false, (568689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [68, 90, 92, 30, 51, 98, 20], ⟨127, true, (76641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [69, 91, 93, 31, 6, 3, 36], ⟨267, true, (120769/1000000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (120769/1000000)⟩, ⟨127, true, (76641/200000)⟩, ⟨146, false, (568689/1000000)⟩, ⟨346, true, (103427/500000)⟩, ⟨246, true, (91641/500000)⟩, ⟨579, true, (97387/1000000)⟩, ⟨569, true, (54721/500000)⟩, ⟨236, true, (119209/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [70, 92, 94, 32, 49, 23, 41], ⟨279, true, (96599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [71, 93, 95, 33, 31, 52, 7], ⟨679, true, (3237/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [71, 86, 41, 96, 44, 81], ⟨78, false, (136171/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [72, 87, 42, 97, 31, 48, 27], ⟨79, true, (102147/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 39, 92, 93, 54, 57, 11], ⟨237, true, (150049/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 40, 93, 94, 105, 9], ⟨247, true, (28693/200000)⟩⟩, ⟨.polynomial 55, [116, 109, 6], ⟨27, true, (306769/1000000)⟩⟩, ⟨.polynomial 56, [115, 114, 10], ⟨34, true, (196427/500000)⟩⟩]
def state54 : List Endpoint := [⟨34, true, (196427/500000)⟩, ⟨27, true, (306769/1000000)⟩, ⟨247, true, (28693/200000)⟩, ⟨237, true, (150049/1000000)⟩, ⟨79, true, (102147/500000)⟩, ⟨78, false, (136171/250000)⟩, ⟨679, true, (3237/20000)⟩, ⟨279, true, (96599/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨34, true, (196427/500000)⟩, ⟨27, true, (306769/1000000)⟩, ⟨247, true, (28693/200000)⟩, ⟨237, true, (150049/1000000)⟩, ⟨79, true, (102147/500000)⟩, ⟨78, false, (136171/250000)⟩, ⟨679, true, (3237/20000)⟩, ⟨279, true, (96599/500000)⟩, ⟨127, true, (76641/200000)⟩, ⟨146, false, (568689/1000000)⟩, ⟨579, true, (97387/1000000)⟩, ⟨569, true, (54721/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨156, true, (173993/1000000)⟩, ⟨567, true, (121263/1000000)⟩, ⟨367, true, (33613/200000)⟩, ⟨356, true, (98877/500000)⟩, ⟨134, false, (431809/500000)⟩, ⟨145, true, (68191/500000)⟩, ⟨15, true, (131093/1000000)⟩, ⟨28, true, (143323/1000000)⟩, ⟨248, true, (29941/250000)⟩, ⟨146, true, (87139/250000)⟩, ⟨358, true, (333201/1000000)⟩, ⟨345, true, (60093/200000)⟩, ⟨129, true, (169207/500000)⟩, ⟨78, true, (160157/500000)⟩, ⟨48, true, (183963/500000)⟩, ⟨14, true, (402729/1000000)⟩, ⟨29, true, (300127/1000000)⟩, ⟨369, true, (188407/1000000)⟩, ⟨157, true, (5281/40000)⟩, ⟨59, true, (1484/15625)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 33, 34, 35, 37, 38, 41, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [77, 72, 15], ⟨37, true, (70813/200000)⟩⟩, ⟨.polynomial 59, [76, 5, 56], ⟨49, true, (195147/500000)⟩⟩, ⟨.polynomial 60, [14, 70, 64], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 78, [5, 10, 58], ⟨249, true, (429663/1000000)⟩⟩, ⟨.polynomial 63, [65, 61, 18], ⟨456, true, (307263/1000000)⟩⟩, ⟨.polynomial 64, [62, 60, 11], ⟨469, true, (6957/20000)⟩⟩, ⟨.polynomial 2, [3, 27, 76, 75, 48], ⟨234, true, (120809/1000000)⟩⟩, ⟨.polynomial 3, [0, 32, 4, 3, 53], ⟨239, true, (196259/1000000)⟩⟩]
def state55 : List Endpoint := [⟨239, true, (196259/1000000)⟩, ⟨234, true, (120809/1000000)⟩, ⟨469, true, (6957/20000)⟩, ⟨456, true, (307263/1000000)⟩, ⟨249, true, (429663/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨49, true, (195147/500000)⟩, ⟨37, true, (70813/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 4, [77, 75, 4, 76, 49], ⟨246, true, (91709/500000)⟩⟩, ⟨.polynomial 5, [6, 32, 79, 73, 47], ⟨235, true, (206341/1000000)⟩⟩, ⟨.polynomial 66, [79, 67, 1, 68, 19], ⟨247, true, (143487/1000000)⟩⟩, ⟨.polynomial 8, [85, 70, 43, 71, 60], ⟨589, true, (5317/50000)⟩⟩, ⟨.polynomial 67, [31, 0, 86, 66, 47], ⟨59, true, (94977/1000000)⟩⟩, ⟨.polynomial 9, [37, 67, 77, 72, 50], ⟨359, true, (60989/500000)⟩⟩, ⟨.polynomial 11, [83, 68, 39, 32, 58], ⟨149, true, (13281/100000)⟩⟩, ⟨.polynomial 12, [35, 38, 89, 85, 58], ⟨38, true, (66897/500000)⟩⟩]
def state56 : List Endpoint := [⟨38, true, (66897/500000)⟩, ⟨149, true, (13281/100000)⟩, ⟨359, true, (60989/500000)⟩, ⟨59, true, (94977/1000000)⟩, ⟨589, true, (5317/50000)⟩, ⟨247, true, (143487/1000000)⟩, ⟨235, true, (206341/1000000)⟩, ⟨246, true, (91709/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 13, [12, 70, 41, 75, 52], ⟨259, true, (8409/62500)⟩⟩, ⟨.polynomial 15, [85, 15, 84, 45, 42, 93, 69], ⟨169, true, (76249/500000)⟩⟩, ⟨.polynomial 16, [81, 45, 71, 18, 41, 93, 67], ⟨378, true, (147449/1000000)⟩⟩, ⟨.polynomial 68, [82, 17, 29, 19, 5, 94, 68], ⟨379, true, (31123/250000)⟩⟩, ⟨.polynomial 18, [31, 40, 87, 94, 3, 91, 67], ⟨256, true, (6613/62500)⟩⟩, ⟨.polynomial 69, [97, 46, 15, 101, 19, 89, 67], ⟨69, true, (114227/1000000)⟩⟩, ⟨.polynomial 23, [45, 51, 96, 14, 6, 5, 72], ⟨289, true, (290027/1000000)⟩⟩, ⟨.polynomial 24, [99, 0, 94, 19, 50, 90, 74], ⟨468, true, (182353/1000000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (182353/1000000)⟩, ⟨289, true, (290027/1000000)⟩, ⟨69, true, (114227/1000000)⟩, ⟨256, true, (6613/62500)⟩, ⟨379, true, (31123/250000)⟩, ⟨378, true, (147449/1000000)⟩, ⟨169, true, (76249/500000)⟩, ⟨259, true, (8409/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 25, [96, 1, 50, 91, 95, 31, 75], ⟨678, true, (33681/250000)⟩⟩, ⟨.polynomial 27, [53, 88, 83, 103, 100, 89, 65], ⟨17, true, (216731/1000000)⟩⟩, ⟨.polynomial 28, [48, 89, 83, 90, 84, 42, 66], ⟨167, true, (162619/1000000)⟩⟩, ⟨.polynomial 29, [20, 58, 96, 90, 24, 88, 44], ⟨257, true, (126069/1000000)⟩⟩, ⟨.polynomial 30, [97, 38, 13, 0, 53, 89, 73], ⟨157, true, (132119/1000000)⟩⟩, ⟨.polynomial 70, [29, 82, 104, 52, 28, 89, 77], ⟨347, true, (22921/200000)⟩⟩, ⟨.polynomial 71, [53, 8, 104, 60, 14, 41, 80], ⟨689, true, (52327/250000)⟩⟩, ⟨.polynomial 34, [24, 13, 97, 98, 28, 25, 77], ⟨369, true, (188557/1000000)⟩⟩]
def state58 : List Endpoint := [⟨369, true, (188557/1000000)⟩, ⟨689, true, (52327/250000)⟩, ⟨347, true, (22921/200000)⟩, ⟨157, true, (132119/1000000)⟩, ⟨257, true, (126069/1000000)⟩, ⟨167, true, (162619/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨678, true, (33681/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 72, [111, 10, 99], ⟨29, true, (300227/1000000)⟩⟩, ⟨.polynomial 39, [110, 11, 1], ⟨39, true, (49473/125000)⟩⟩, ⟨.polynomial 40, [109, 8, 92], ⟨14, true, (402731/1000000)⟩⟩, ⟨.polynomial 41, [111, 106, 11], ⟨48, true, (368353/1000000)⟩⟩, ⟨.polynomial 43, [108, 107, 11], ⟨78, true, (80181/250000)⟩⟩, ⟨.polynomial 44, [108, 15, 6], ⟨89, true, (83307/200000)⟩⟩, ⟨.polynomial 45, [27, 45, 93], ⟨249, true, (85937/200000)⟩⟩, ⟨.polynomial 73, [18, 107, 52], ⟨125, true, (372801/1000000)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (372801/1000000)⟩, ⟨249, true, (85937/200000)⟩, ⟨89, true, (83307/200000)⟩, ⟨78, true, (80181/250000)⟩, ⟨48, true, (368353/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨39, true, (49473/125000)⟩, ⟨29, true, (300227/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨125, true, (372801/1000000)⟩, ⟨249, true, (85937/200000)⟩, ⟨89, true, (83307/200000)⟩, ⟨78, true, (80181/250000)⟩, ⟨48, true, (368353/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨39, true, (49473/125000)⟩, ⟨29, true, (300227/1000000)⟩, ⟨369, true, (188557/1000000)⟩, ⟨347, true, (22921/200000)⟩, ⟨157, true, (132119/1000000)⟩, ⟨257, true, (126069/1000000)⟩, ⟨167, true, (162619/1000000)⟩, ⟨69, true, (114227/1000000)⟩, ⟨256, true, (6613/62500)⟩, ⟨379, true, (31123/250000)⟩, ⟨378, true, (147449/1000000)⟩, ⟨169, true, (76249/500000)⟩, ⟨259, true, (8409/62500)⟩, ⟨38, true, (66897/500000)⟩, ⟨149, true, (13281/100000)⟩, ⟨359, true, (60989/500000)⟩, ⟨59, true, (94977/1000000)⟩, ⟨247, true, (143487/1000000)⟩, ⟨235, true, (206341/1000000)⟩, ⟨246, true, (91709/500000)⟩, ⟨239, true, (196259/1000000)⟩, ⟨234, true, (120809/1000000)⟩, ⟨469, true, (6957/20000)⟩, ⟨456, true, (307263/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨37, true, (70813/200000)⟩, ⟨27, true, (306769/1000000)⟩, ⟨237, true, (150049/1000000)⟩, ⟨78, false, (136171/250000)⟩, ⟨127, true, (76641/200000)⟩, ⟨146, false, (568689/1000000)⟩, ⟨579, true, (97387/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨37, false, (166519/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 43, 45, 48, 49, 50, 52, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [73, 72, 17], ⟨129, true, (169249/500000)⟩⟩, ⟨.polynomial 74, [10, 69, 67], ⟨345, true, (60121/200000)⟩⟩, ⟨.polynomial 75, [11, 17, 62], ⟨349, true, (332097/1000000)⟩⟩, ⟨.polynomial 48, [71, 19, 61], ⟨358, true, (333449/1000000)⟩⟩, ⟨.polynomial 49, [67, 66, 16], ⟨146, true, (348619/1000000)⟩⟩, ⟨.polynomial 50, [9, 62], ⟨248, true, (119903/1000000)⟩⟩, ⟨.polynomial 51, [38, 40], ⟨28, true, (143433/1000000)⟩⟩, ⟨.polynomial 52, [12, 61], ⟨15, true, (65547/500000)⟩⟩]
def state60 : List Endpoint := [⟨15, true, (65547/500000)⟩, ⟨28, true, (143433/1000000)⟩, ⟨248, true, (119903/1000000)⟩, ⟨146, true, (348619/1000000)⟩, ⟨358, true, (333449/1000000)⟩, ⟨349, true, (332097/1000000)⟩, ⟨345, true, (60121/200000)⟩, ⟨129, true, (169249/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 76, [37, 44], ⟨145, true, (68227/500000)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (431773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 82, 23, 94, 93, 34, 31], ⟨356, true, (6183/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 83, 24, 95, 42, 44, 26], ⟨367, true, (84123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 84, 25, 96, 52, 23, 49], ⟨567, true, (121317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 8, 86, 38, 31, 77, 72], ⟨569, true, (109523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 77, 49, 37, 32, 78, 73], ⟨579, true, (1522/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 32, 87, 88, 89, 16], ⟨246, true, (183421/1000000)⟩⟩]
def state61 : List Endpoint := [⟨246, true, (183421/1000000)⟩, ⟨579, true, (1522/15625)⟩, ⟨569, true, (109523/1000000)⟩, ⟨567, true, (121317/1000000)⟩, ⟨367, true, (84123/500000)⟩, ⟨356, true, (6183/31250)⟩, ⟨134, false, (431773/500000)⟩, ⟨145, true, (68227/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 33, 88, 89, 43, 87, 13], ⟨346, true, (103489/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 34, 89, 90, 68, 37], ⟨146, false, (568671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [63, 84, 86, 27, 48, 92, 18], ⟨127, true, (383249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [64, 85, 87, 28, 57, 3, 33], ⟨267, true, (120853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 86, 88, 29, 46, 21, 38], ⟨279, true, (38707/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [66, 87, 89, 30, 29, 49, 7], ⟨679, true, (32397/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [66, 80, 38, 90, 41, 75], ⟨78, false, (272323/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [67, 81, 39, 91, 29, 45, 25], ⟨79, true, (102219/500000)⟩⟩]
def state62 : List Endpoint := [⟨79, true, (102219/500000)⟩, ⟨78, false, (272323/500000)⟩, ⟨679, true, (32397/200000)⟩, ⟨279, true, (38707/200000)⟩, ⟨267, true, (120853/1000000)⟩, ⟨127, true, (383249/1000000)⟩, ⟨146, false, (568671/1000000)⟩, ⟨346, true, (103489/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 36, 86, 87, 51, 54, 62], ⟨237, true, (37521/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 37, 87, 88, 99, 9], ⟨247, true, (35873/250000)⟩⟩, ⟨.polynomial 55, [110, 103, 6], ⟨27, true, (306853/1000000)⟩⟩, ⟨.polynomial 56, [109, 108, 10], ⟨34, true, (196489/500000)⟩⟩, ⟨.polynomial 57, [110, 105, 16], ⟨37, true, (177123/500000)⟩⟩, ⟨.polynomial 59, [109, 5, 89], ⟨49, true, (195219/500000)⟩⟩, ⟨.polynomial 78, [4, 9, 90], ⟨249, true, (430027/1000000)⟩⟩, ⟨.polynomial 63, [97, 93, 18], ⟨456, true, (307317/1000000)⟩⟩]
def state63 : List Endpoint := [⟨456, true, (307317/1000000)⟩, ⟨249, true, (430027/1000000)⟩, ⟨49, true, (195219/500000)⟩, ⟨37, true, (177123/500000)⟩, ⟨34, true, (196489/500000)⟩, ⟨27, true, (306853/1000000)⟩, ⟨247, true, (35873/250000)⟩, ⟨237, true, (37521/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨456, true, (307317/1000000)⟩, ⟨249, true, (430027/1000000)⟩, ⟨49, true, (195219/500000)⟩, ⟨37, true, (177123/500000)⟩, ⟨34, true, (196489/500000)⟩, ⟨27, true, (306853/1000000)⟩, ⟨237, true, (37521/250000)⟩, ⟨78, false, (272323/500000)⟩, ⟨679, true, (32397/200000)⟩, ⟨279, true, (38707/200000)⟩, ⟨127, true, (383249/1000000)⟩, ⟨146, false, (568671/1000000)⟩, ⟨579, true, (1522/15625)⟩, ⟨569, true, (109523/1000000)⟩, ⟨356, true, (6183/31250)⟩, ⟨134, false, (431773/500000)⟩, ⟨145, true, (68227/500000)⟩, ⟨15, true, (65547/500000)⟩, ⟨28, true, (143433/1000000)⟩, ⟨248, true, (119903/1000000)⟩, ⟨146, true, (348619/1000000)⟩, ⟨358, true, (333449/1000000)⟩, ⟨345, true, (60121/200000)⟩, ⟨129, true, (169249/500000)⟩, ⟨78, true, (80181/250000)⟩, ⟨48, true, (368353/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨29, true, (300227/1000000)⟩, ⟨369, true, (188557/1000000)⟩, ⟨157, true, (132119/1000000)⟩, ⟨59, true, (94977/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨37, false, (166519/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 35, 36, 37, 39, 40, 42, 54, 62, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 64, [55, 53, 8], ⟨469, true, (69597/200000)⟩⟩, ⟨.polynomial 2, [32, 20, 69, 68, 41], ⟨234, true, (120859/1000000)⟩⟩, ⟨.polynomial 3, [0, 25, 33, 3, 46], ⟨239, true, (196417/1000000)⟩⟩, ⟨.polynomial 4, [70, 68, 4, 69, 42], ⟨246, true, (183477/1000000)⟩⟩, ⟨.polynomial 5, [35, 25, 72, 66, 40], ⟨235, true, (206451/1000000)⟩⟩, ⟨.polynomial 66, [72, 60, 1, 61, 16], ⟨247, true, (143501/1000000)⟩⟩, ⟨.polynomial 9, [28, 58, 68, 63, 41], ⟨359, true, (122001/1000000)⟩⟩, ⟨.polynomial 11, [74, 59, 30, 23, 49], ⟨149, true, (132853/1000000)⟩⟩]
def state64 : List Endpoint := [⟨149, true, (132853/1000000)⟩, ⟨359, true, (122001/1000000)⟩, ⟨247, true, (143501/1000000)⟩, ⟨235, true, (206451/1000000)⟩, ⟨246, true, (183477/1000000)⟩, ⟨239, true, (196417/1000000)⟩, ⟨234, true, (120859/1000000)⟩, ⟨469, true, (69597/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 12, [26, 29, 80, 76, 49], ⟨38, true, (3347/25000)⟩⟩, ⟨.polynomial 13, [10, 61, 32, 66, 43], ⟨259, true, (134623/1000000)⟩⟩, ⟨.polynomial 15, [76, 12, 75, 36, 33, 84, 60], ⟨169, true, (152529/1000000)⟩⟩, ⟨.polynomial 16, [72, 36, 62, 15, 32, 84, 58], ⟨378, true, (147557/1000000)⟩⟩, ⟨.polynomial 68, [73, 14, 24, 16, 5, 85, 59], ⟨379, true, (1946/15625)⟩⟩, ⟨.polynomial 18, [26, 31, 78, 85, 3, 82, 58], ⟨256, true, (105843/1000000)⟩⟩, ⟨.polynomial 69, [88, 37, 13, 92, 16, 80, 58], ⟨69, true, (57133/500000)⟩⟩, ⟨.polynomial 23, [36, 42, 87, 12, 6, 5, 63], ⟨289, true, (290301/1000000)⟩⟩]
def state65 : List Endpoint := [⟨289, true, (290301/1000000)⟩, ⟨69, true, (57133/500000)⟩, ⟨256, true, (105843/1000000)⟩, ⟨379, true, (1946/15625)⟩, ⟨378, true, (147557/1000000)⟩, ⟨169, true, (152529/1000000)⟩, ⟨259, true, (134623/1000000)⟩, ⟨38, true, (3347/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 24, [90, 0, 85, 17, 41, 81, 65], ⟨468, true, (45633/250000)⟩⟩, ⟨.polynomial 25, [87, 1, 41, 82, 86, 26, 66], ⟨678, true, (26979/200000)⟩⟩, ⟨.polynomial 28, [38, 79, 73, 80, 74, 32, 56], ⟨167, true, (81323/500000)⟩⟩, ⟨.polynomial 29, [17, 48, 86, 80, 50, 78, 34], ⟨257, true, (126101/1000000)⟩⟩, ⟨.polynomial 30, [87, 32, 12, 0, 43, 79, 63], ⟨157, true, (33039/250000)⟩⟩, ⟨.polynomial 70, [25, 72, 94, 42, 24, 79, 67], ⟨347, true, (14333/125000)⟩⟩, ⟨.polynomial 71, [43, 7, 94, 50, 13, 35, 70], ⟨689, true, (209497/1000000)⟩⟩, ⟨.polynomial 34, [21, 12, 87, 88, 54, 22, 67], ⟨369, true, (188617/1000000)⟩⟩]
def state66 : List Endpoint := [⟨369, true, (188617/1000000)⟩, ⟨689, true, (209497/1000000)⟩, ⟨347, true, (14333/125000)⟩, ⟨157, true, (33039/250000)⟩, ⟨257, true, (126101/1000000)⟩, ⟨167, true, (81323/500000)⟩, ⟨678, true, (26979/200000)⟩, ⟨468, true, (45633/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 72, [101, 9, 89], ⟨29, true, (150133/500000)⟩⟩, ⟨.polynomial 39, [100, 10, 1], ⟨39, true, (395883/1000000)⟩⟩, ⟨.polynomial 41, [100, 95, 9], ⟨48, true, (92133/250000)⟩⟩, ⟨.polynomial 43, [97, 96, 9], ⟨78, true, (64179/200000)⟩⟩, ⟨.polynomial 44, [97, 13, 5], ⟨89, true, (416763/1000000)⟩⟩, ⟨.polynomial 45, [23, 38, 82], ⟨249, true, (107509/250000)⟩⟩, ⟨.polynomial 47, [96, 95, 19], ⟨129, true, (338529/1000000)⟩⟩, ⟨.polynomial 74, [9, 92, 90], ⟨345, true, (37583/125000)⟩⟩]
def state67 : List Endpoint := [⟨345, true, (37583/125000)⟩, ⟨129, true, (338529/1000000)⟩, ⟨249, true, (107509/250000)⟩, ⟨89, true, (416763/1000000)⟩, ⟨78, true, (64179/200000)⟩, ⟨48, true, (92133/250000)⟩, ⟨39, true, (395883/1000000)⟩, ⟨29, true, (150133/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 75, [10, 19, 85], ⟨349, true, (20763/62500)⟩⟩, ⟨.polynomial 48, [94, 21, 84], ⟨358, true, (333557/1000000)⟩⟩, ⟨.polynomial 49, [90, 89, 15], ⟨146, true, (174323/500000)⟩⟩, ⟨.polynomial 50, [8, 85], ⟨248, true, (59981/500000)⟩⟩, ⟨.polynomial 51, [41, 43], ⟨28, true, (35871/250000)⟩⟩, ⟨.polynomial 76, [37, 48], ⟨145, true, (136483/1000000)⟩⟩, ⟨.polynomial 77, [0], ⟨134, false, (863517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 104, 24, 116, 115, 34, 32], ⟨356, true, (197899/1000000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (197899/1000000)⟩, ⟨134, false, (863517/1000000)⟩, ⟨145, true, (136483/1000000)⟩, ⟨28, true, (35871/250000)⟩, ⟨248, true, (59981/500000)⟩, ⟨146, true, (174323/500000)⟩, ⟨358, true, (333557/1000000)⟩, ⟨349, true, (20763/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨356, true, (197899/1000000)⟩, ⟨134, false, (863517/1000000)⟩, ⟨145, true, (136483/1000000)⟩, ⟨28, true, (35871/250000)⟩, ⟨248, true, (59981/500000)⟩, ⟨146, true, (174323/500000)⟩, ⟨358, true, (333557/1000000)⟩, ⟨349, true, (20763/62500)⟩, ⟨345, true, (37583/125000)⟩, ⟨129, true, (338529/1000000)⟩, ⟨249, true, (107509/250000)⟩, ⟨89, true, (416763/1000000)⟩, ⟨78, true, (64179/200000)⟩, ⟨48, true, (92133/250000)⟩, ⟨39, true, (395883/1000000)⟩, ⟨29, true, (150133/500000)⟩, ⟨369, true, (188617/1000000)⟩, ⟨347, true, (14333/125000)⟩, ⟨157, true, (33039/250000)⟩, ⟨167, true, (81323/500000)⟩, ⟨69, true, (57133/500000)⟩, ⟨256, true, (105843/1000000)⟩, ⟨379, true, (1946/15625)⟩, ⟨378, true, (147557/1000000)⟩, ⟨169, true, (152529/1000000)⟩, ⟨259, true, (134623/1000000)⟩, ⟨38, true, (3347/25000)⟩, ⟨149, true, (132853/1000000)⟩, ⟨247, true, (143501/1000000)⟩, ⟨246, true, (183477/1000000)⟩, ⟨239, true, (196417/1000000)⟩, ⟨234, true, (120859/1000000)⟩, ⟨469, true, (69597/200000)⟩, ⟨37, true, (177123/500000)⟩, ⟨237, true, (37521/250000)⟩, ⟨127, true, (383249/1000000)⟩, ⟨15, true, (65547/500000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨59, true, (94977/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨37, false, (166519/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 43, 46, 50, 57, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 72, 20, 84, 33, 34, 22], ⟨367, true, (168317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 6, 74, 30, 26, 65, 60], ⟨569, true, (27389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 65, 37, 30, 27, 66, 61], ⟨579, true, (12177/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 27, 75, 76, 77, 13], ⟨246, true, (183479/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 28, 76, 77, 35, 75, 11], ⟨346, true, (20703/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [52, 29, 77, 78, 57, 32], ⟨146, false, (71083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 72, 74, 23, 46, 2, 27], ⟨267, true, (60443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [53, 73, 75, 24, 37, 17, 32], ⟨279, true, (24209/125000)⟩⟩]
def state69 : List Endpoint := [⟨279, true, (24209/125000)⟩, ⟨267, true, (60443/500000)⟩, ⟨146, false, (71083/125000)⟩, ⟨346, true, (20703/100000)⟩, ⟨246, true, (183479/1000000)⟩, ⟨579, true, (12177/125000)⟩, ⟨569, true, (27389/250000)⟩, ⟨367, true, (168317/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [54, 74, 76, 25, 24, 40, 6], ⟨679, true, (162039/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [54, 67, 32, 77, 35, 62], ⟨78, false, (544631/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [55, 68, 33, 78, 24, 48, 21], ⟨79, true, (12781/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 30, 73, 74, 42, 50, 51], ⟨237, true, (150099/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 31, 74, 75, 86, 8], ⟨247, true, (143503/1000000)⟩⟩, ⟨.polynomial 55, [97, 90, 6], ⟨27, true, (153443/500000)⟩⟩, ⟨.polynomial 56, [96, 95, 9], ⟨34, true, (39303/100000)⟩⟩, ⟨.polynomial 57, [97, 92, 14], ⟨37, true, (354317/1000000)⟩⟩]
def state70 : List Endpoint := [⟨37, true, (354317/1000000)⟩, ⟨34, true, (39303/100000)⟩, ⟨27, true, (153443/500000)⟩, ⟨247, true, (143503/1000000)⟩, ⟨237, true, (150099/1000000)⟩, ⟨79, true, (12781/62500)⟩, ⟨78, false, (544631/1000000)⟩, ⟨679, true, (162039/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 59, [96, 5, 76], ⟨49, true, (12203/31250)⟩⟩, ⟨.polynomial 78, [4, 9, 77], ⟨249, true, (17207/40000)⟩⟩, ⟨.polynomial 64, [80, 78, 9], ⟨469, true, (348039/1000000)⟩⟩, ⟨.polynomial 2, [58, 23, 94, 93, 67], ⟨234, true, (120881/1000000)⟩⟩, ⟨.polynomial 3, [0, 29, 59, 2, 72], ⟨239, true, (196481/1000000)⟩⟩, ⟨.polynomial 4, [95, 93, 3, 94, 68], ⟨246, true, (183501/1000000)⟩⟩, ⟨.polynomial 5, [61, 28, 97, 91, 66], ⟨235, true, (206499/1000000)⟩⟩, ⟨.polynomial 66, [97, 85, 1, 86, 17], ⟨247, true, (143507/1000000)⟩⟩]
def state71 : List Endpoint := [⟨247, true, (143507/1000000)⟩, ⟨235, true, (206499/1000000)⟩, ⟨246, true, (183501/1000000)⟩, ⟨239, true, (196481/1000000)⟩, ⟨234, true, (120881/1000000)⟩, ⟨469, true, (348039/1000000)⟩, ⟨249, true, (17207/40000)⟩, ⟨49, true, (12203/31250)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨247, true, (143507/1000000)⟩, ⟨235, true, (206499/1000000)⟩, ⟨239, true, (196481/1000000)⟩, ⟨234, true, (120881/1000000)⟩, ⟨469, true, (348039/1000000)⟩, ⟨249, true, (17207/40000)⟩, ⟨49, true, (12203/31250)⟩, ⟨37, true, (354317/1000000)⟩, ⟨34, true, (39303/100000)⟩, ⟨27, true, (153443/500000)⟩, ⟨237, true, (150099/1000000)⟩, ⟨78, false, (544631/1000000)⟩, ⟨279, true, (24209/125000)⟩, ⟨579, true, (12177/125000)⟩, ⟨569, true, (27389/250000)⟩, ⟨356, true, (197899/1000000)⟩, ⟨134, false, (863517/1000000)⟩, ⟨145, true, (136483/1000000)⟩, ⟨28, true, (35871/250000)⟩, ⟨146, true, (174323/500000)⟩, ⟨358, true, (333557/1000000)⟩, ⟨345, true, (37583/125000)⟩, ⟨129, true, (338529/1000000)⟩, ⟨78, true, (64179/200000)⟩, ⟨48, true, (92133/250000)⟩, ⟨29, true, (150133/500000)⟩, ⟨369, true, (188617/1000000)⟩, ⟨157, true, (33039/250000)⟩, ⟨15, true, (65547/500000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨59, true, (94977/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨37, false, (166519/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 36, 37, 39, 40, 42, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 9, [21, 49, 59, 54, 34], ⟨359, true, (122011/1000000)⟩⟩, ⟨.polynomial 11, [65, 50, 23, 18, 41], ⟨149, true, (132869/1000000)⟩⟩, ⟨.polynomial 12, [20, 22, 71, 67, 41], ⟨38, true, (66959/500000)⟩⟩, ⟨.polynomial 13, [8, 52, 25, 57, 36], ⟨259, true, (67327/500000)⟩⟩, ⟨.polynomial 15, [67, 10, 66, 33, 26, 75, 51], ⟨169, true, (152541/1000000)⟩⟩, ⟨.polynomial 16, [63, 29, 53, 13, 25, 75, 49], ⟨378, true, (73801/500000)⟩⟩, ⟨.polynomial 68, [64, 12, 19, 14, 5, 76, 50], ⟨379, true, (62283/500000)⟩⟩, ⟨.polynomial 69, [78, 29, 11, 82, 13, 70, 49], ⟨69, true, (114281/1000000)⟩⟩]
def state72 : List Endpoint := [⟨69, true, (114281/1000000)⟩, ⟨379, true, (62283/500000)⟩, ⟨378, true, (73801/500000)⟩, ⟨169, true, (152541/1000000)⟩, ⟨259, true, (67327/500000)⟩, ⟨38, true, (66959/500000)⟩, ⟨149, true, (132869/1000000)⟩, ⟨359, true, (122011/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 23, [28, 33, 77, 10, 5, 4, 53], ⟨289, true, (145207/500000)⟩⟩, ⟨.polynomial 24, [80, 0, 75, 14, 33, 71, 55], ⟨468, true, (36521/200000)⟩⟩, ⟨.polynomial 25, [77, 1, 33, 72, 76, 22, 56], ⟨678, true, (26993/200000)⟩⟩, ⟨.polynomial 28, [30, 69, 63, 70, 64, 26, 47], ⟨167, true, (162657/1000000)⟩⟩, ⟨.polynomial 29, [15, 39, 76, 70, 43, 68, 28], ⟨257, true, (63057/500000)⟩⟩, ⟨.polynomial 30, [77, 26, 11, 0, 35, 69, 54], ⟨157, true, (13217/100000)⟩⟩, ⟨.polynomial 70, [22, 62, 84, 34, 21, 69, 57], ⟨347, true, (1792/15625)⟩⟩, ⟨.polynomial 71, [35, 7, 84, 41, 12, 29, 60], ⟨689, true, (104787/500000)⟩⟩]
def state73 : List Endpoint := [⟨689, true, (104787/500000)⟩, ⟨347, true, (1792/15625)⟩, ⟨157, true, (13217/100000)⟩, ⟨257, true, (63057/500000)⟩, ⟨167, true, (162657/1000000)⟩, ⟨678, true, (26993/200000)⟩, ⟨468, true, (36521/200000)⟩, ⟨289, true, (145207/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 34, [19, 11, 77, 78, 47, 20, 58], ⟨369, true, (94321/500000)⟩⟩, ⟨.polynomial 72, [91, 9, 79], ⟨29, true, (300281/1000000)⟩⟩, ⟨.polynomial 39, [90, 10, 1], ⟨39, true, (395923/1000000)⟩⟩, ⟨.polynomial 41, [90, 85, 9], ⟨48, true, (73721/200000)⟩⟩, ⟨.polynomial 43, [87, 86, 9], ⟨78, true, (64193/200000)⟩⟩, ⟨.polynomial 44, [87, 13, 5], ⟨89, true, (83371/200000)⟩⟩, ⟨.polynomial 45, [22, 34, 72], ⟨249, true, (430179/1000000)⟩⟩, ⟨.polynomial 47, [86, 85, 18], ⟨129, true, (338541/1000000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (338541/1000000)⟩, ⟨249, true, (430179/1000000)⟩, ⟨89, true, (83371/200000)⟩, ⟨78, true, (64193/200000)⟩, ⟨48, true, (73721/200000)⟩, ⟨39, true, (395923/1000000)⟩, ⟨29, true, (300281/1000000)⟩, ⟨369, true, (94321/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 75, [9, 17, 74], ⟨349, true, (166127/500000)⟩⟩, ⟨.polynomial 48, [83, 19, 73], ⟨358, true, (166801/500000)⟩⟩, ⟨.polynomial 49, [79, 78, 14], ⟨146, true, (348657/1000000)⟩⟩, ⟨.polynomial 50, [7, 74], ⟨248, true, (23997/200000)⟩⟩, ⟨.polynomial 51, [37, 39], ⟨28, true, (8969/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 91, 21, 103, 102, 30, 28], ⟨356, true, (197917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 92, 22, 104, 37, 40, 23], ⟨367, true, (168347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [63, 0, 98, 103, 59, 90, 17], ⟨156, true, (87007/500000)⟩⟩]
def state75 : List Endpoint := [⟨156, true, (87007/500000)⟩, ⟨367, true, (168347/1000000)⟩, ⟨356, true, (197917/1000000)⟩, ⟨28, true, (8969/62500)⟩, ⟨248, true, (23997/200000)⟩, ⟨146, true, (348657/1000000)⟩, ⟨358, true, (166801/500000)⟩, ⟨349, true, (166127/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨156, true, (87007/500000)⟩, ⟨367, true, (168347/1000000)⟩, ⟨356, true, (197917/1000000)⟩, ⟨28, true, (8969/62500)⟩, ⟨248, true, (23997/200000)⟩, ⟨146, true, (348657/1000000)⟩, ⟨358, true, (166801/500000)⟩, ⟨349, true, (166127/500000)⟩, ⟨129, true, (338541/1000000)⟩, ⟨249, true, (430179/1000000)⟩, ⟨89, true, (83371/200000)⟩, ⟨78, true, (64193/200000)⟩, ⟨48, true, (73721/200000)⟩, ⟨39, true, (395923/1000000)⟩, ⟨29, true, (300281/1000000)⟩, ⟨347, true, (1792/15625)⟩, ⟨167, true, (162657/1000000)⟩, ⟨378, true, (73801/500000)⟩, ⟨169, true, (152541/1000000)⟩, ⟨259, true, (67327/500000)⟩, ⟨149, true, (132869/1000000)⟩, ⟨239, true, (196481/1000000)⟩, ⟨234, true, (120881/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨59, true, (94977/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 26, 27, 28, 30, 34, 35, 61, 62, 63, 65, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [29, 18, 52, 53, 54, 9], ⟨246, true, (91751/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [30, 19, 53, 54, 23, 52, 8], ⟨346, true, (51763/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [31, 20, 54, 55, 34, 22], ⟨146, false, (568661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [31, 49, 51, 18, 24, 12, 22], ⟨279, true, (193727/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [31, 42, 21, 52, 17, 28, 14], ⟨79, true, (204519/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 21, 47, 48, 59, 4], ⟨247, true, (35877/250000)⟩⟩, ⟨.polynomial 56, [68, 67, 4], ⟨34, true, (98263/250000)⟩⟩, ⟨.polynomial 57, [69, 64, 8], ⟨37, true, (354347/1000000)⟩⟩]
def state76 : List Endpoint := [⟨37, true, (354347/1000000)⟩, ⟨34, true, (98263/250000)⟩, ⟨247, true, (35877/250000)⟩, ⟨79, true, (204519/1000000)⟩, ⟨279, true, (193727/1000000)⟩, ⟨146, false, (568661/1000000)⟩, ⟨346, true, (51763/250000)⟩, ⟨246, true, (91751/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 59, [68, 3, 48], ⟨49, true, (390519/1000000)⟩⟩, ⟨.polynomial 78, [3, 5, 49], ⟨249, true, (86047/200000)⟩⟩, ⟨.polynomial 2, [35, 14, 65, 64, 40], ⟨234, true, (120889/1000000)⟩⟩, ⟨.polynomial 3, [0, 19, 36, 1, 43], ⟨239, true, (196507/1000000)⟩⟩, ⟨.polynomial 12, [15, 18, 71, 67, 43], ⟨38, true, (66967/500000)⟩⟩, ⟨.polynomial 13, [3, 52, 21, 57, 39], ⟨259, true, (134667/1000000)⟩⟩, ⟨.polynomial 15, [67, 5, 66, 37, 22, 75, 51], ⟨169, true, (30509/200000)⟩⟩, ⟨.polynomial 16, [63, 27, 53, 8, 21, 75, 49], ⟨378, true, (147621/1000000)⟩⟩]
def state77 : List Endpoint := [⟨378, true, (147621/1000000)⟩, ⟨169, true, (30509/200000)⟩, ⟨259, true, (134667/1000000)⟩, ⟨38, true, (66967/500000)⟩, ⟨239, true, (196507/1000000)⟩, ⟨234, true, (120889/1000000)⟩, ⟨249, true, (86047/200000)⟩, ⟨49, true, (390519/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨378, true, (147621/1000000)⟩, ⟨169, true, (30509/200000)⟩, ⟨259, true, (134667/1000000)⟩, ⟨38, true, (66967/500000)⟩, ⟨239, true, (196507/1000000)⟩, ⟨249, true, (86047/200000)⟩, ⟨37, true, (354347/1000000)⟩, ⟨34, true, (98263/250000)⟩, ⟨279, true, (193727/1000000)⟩, ⟨156, true, (87007/500000)⟩, ⟨356, true, (197917/1000000)⟩, ⟨146, true, (348657/1000000)⟩, ⟨358, true, (166801/500000)⟩, ⟨78, true, (64193/200000)⟩, ⟨48, true, (73721/200000)⟩, ⟨29, true, (300281/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 21, 22, 27, 28, 30, 39, 44, 49, 51, 52, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 23, [12, 15, 39, 4, 3, 2, 19], ⟨289, true, (14523/50000)⟩⟩, ⟨.polynomial 24, [42, 0, 37, 6, 15, 33, 21], ⟨468, true, (36527/200000)⟩⟩, ⟨.polynomial 25, [39, 1, 15, 34, 38, 10, 22], ⟨678, true, (67497/500000)⟩⟩, ⟨.polynomial 28, [14, 32, 27, 33, 28, 13, 20], ⟨167, true, (81331/500000)⟩⟩, ⟨.polynomial 70, [11, 25, 44, 16, 10, 30, 22], ⟨347, true, (114699/1000000)⟩⟩, ⟨.polynomial 31, [17, 43, 44, 33, 8, 14, 24], ⟨168, true, (135623/1000000)⟩⟩, ⟨.polynomial 41, [47, 42, 4], ⟨48, true, (73727/200000)⟩⟩, ⟨.polynomial 79, [45, 43, 1], ⟨18, true, (321623/1000000)⟩⟩]
def state78 : List Endpoint := [⟨18, true, (321623/1000000)⟩, ⟨48, true, (73727/200000)⟩, ⟨168, true, (135623/1000000)⟩, ⟨347, true, (114699/1000000)⟩, ⟨167, true, (81331/500000)⟩, ⟨678, true, (67497/500000)⟩, ⟨468, true, (36527/200000)⟩, ⟨289, true, (14523/50000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 43, [45, 44, 5], ⟨78, true, (160497/500000)⟩⟩, ⟨.polynomial 47, [42, 41, 10], ⟨129, true, (67709/200000)⟩⟩, ⟨.polynomial 74, [5, 39, 37], ⟨345, true, (300699/1000000)⟩⟩, ⟨.polynomial 48, [40, 11, 32], ⟨358, true, (333621/1000000)⟩⟩, ⟨.polynomial 49, [37, 36, 8], ⟨146, true, (174331/500000)⟩⟩, ⟨.polynomial 80, [2], ⟨135, false, (699301/1000000)⟩⟩]
def state79 : List Endpoint := [⟨135, false, (699301/1000000)⟩, ⟨146, true, (174331/500000)⟩, ⟨358, true, (333621/1000000)⟩, ⟨345, true, (300699/1000000)⟩, ⟨129, true, (67709/200000)⟩, ⟨78, true, (160497/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-73727/200000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-321623/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-402731/1000000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-67709/200000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-333621/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((699301/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-174331/500000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-160497/500000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6]), (-1,[1])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor25 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (73727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((73727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (321623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((321623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (402731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((402731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (67709/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((67709/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (333621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((333621/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (699301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((699301/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (174331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((174331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (160497/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((160497/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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

def terminalBox : Box := [((8513/62500),(219179/500000)), ((67849/500000),(202573/500000)), ((569023/1000000),(406643/500000)), ((248173/500000),(798471/1000000)), ((253461/500000),(798471/1000000)), ((59497/100000),(821553/1000000)), ((164883/1000000),(202573/500000)), ((221511/1000000),(237363/500000)), ((306209/500000),(208011/250000)), ((461019/1000000),(732441/1000000)), ((10739/12500),1), ((8513/62500),(91489/200000)), ((27731/100000),(568859/1000000)), ((85211/100000),1)]

def box0 : Box := [((31/251),(118441/250000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((464113/1000000),(220/251)), ((23343/55000),(849927/1000000)), ((529671/1000000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((404919/500000),1), ((31/251),(25393/50000)), ((170067/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(464113/1000000)⟩, ⟨0,11,false,(25393/50000)⟩, ⟨1,10,true,(708457/1000000)⟩, ⟨2,0,false,(69359/125000)⟩, ⟨3,0,false,(118441/250000)⟩, ⟨4,12,true,(170067/1000000)⟩, ⟨5,10,true,(404919/500000)⟩, ⟨6,4,false,(849927/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(118441/250000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((464113/1000000),(220/251)), ((23343/55000),(849927/1000000)), ((529671/1000000),(107901/125000)), ((62863/500000),(28921/62500)), ((43301/200000),(260347/500000)), ((270189/500000),(220/251)), ((419561/1000000),(390927/500000)), ((404919/500000),1), ((31/251),(25393/50000)), ((170067/1000000),(31657/55000)), ((733203/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(107901/125000)⟩, ⟨7,13,true,(733203/1000000)⟩, ⟨8,6,true,(62863/500000)⟩, ⟨9,6,false,(13723/25000)⟩, ⟨10,9,false,(390927/500000)⟩, ⟨11,6,false,(28921/62500)⟩, ⟨12,8,true,(270189/500000)⟩, ⟨13,7,false,(260347/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(118441/250000)), ((62863/500000),(28921/62500)), ((538141/1000000),(437137/500000)), ((464113/1000000),(849927/1000000)), ((464113/1000000),(849927/1000000)), ((529671/1000000),(107901/125000)), ((62863/500000),(28921/62500)), ((43301/200000),(260347/500000)), ((270189/500000),(220/251)), ((444499/1000000),(390927/500000)), ((404919/500000),1), ((31/251),(25393/50000)), ((170067/1000000),(31657/55000)), ((733203/1000000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(444499/1000000)⟩, ⟨15,3,false,(107901/125000)⟩, ⟨16,2,false,(437137/500000)⟩, ⟨17,1,true,(62863/500000)⟩, ⟨18,1,false,(28921/62500)⟩, ⟨19,3,false,(849927/1000000)⟩, ⟨19,4,true,(464113/1000000)⟩, ⟨20,2,true,(538141/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1553/12500),(460477/1000000)), ((125851/1000000),(28921/62500)), ((538141/1000000),(437137/500000)), ((24607/50000),(849927/1000000)), ((464113/1000000),(849927/1000000)), ((279851/500000),(107901/125000)), ((62863/500000),(28921/62500)), ((43301/200000),(260347/500000)), ((270189/500000),(220/251)), ((444499/1000000),(390927/500000)), ((404919/500000),1), ((124261/1000000),(120323/250000)), ((170067/1000000),(31657/55000)), ((733203/1000000),1)]
def cutGroup3 : List Cut := [⟨20,5,true,(531329/1000000)⟩, ⟨21,0,true,(1553/12500)⟩, ⟨22,1,true,(125851/1000000)⟩, ⟨0,3,true,(24607/50000)⟩, ⟨0,11,false,(120323/250000)⟩, ⟨3,0,false,(460477/1000000)⟩, ⟨23,11,true,(124261/1000000)⟩, ⟨24,5,true,(279851/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1553/12500),(460477/1000000)), ((125851/1000000),(28921/62500)), ((538141/1000000),(170811/200000)), ((24607/50000),(849927/1000000)), ((464113/1000000),(5163/6250)), ((279851/500000),(841089/1000000)), ((64867/500000),(28921/62500)), ((43301/200000),(260347/500000)), ((270189/500000),(220/251)), ((444499/1000000),(390927/500000)), ((209033/250000),1), ((124261/1000000),(120323/250000)), ((15053/62500),(31657/55000)), ((800653/1000000),1)]
def cutGroup4 : List Cut := [⟨4,12,true,(15053/62500)⟩, ⟨25,2,false,(435921/500000)⟩, ⟨5,2,false,(170811/200000)⟩, ⟨5,10,true,(209033/250000)⟩, ⟨6,4,false,(5163/6250)⟩, ⟨7,5,false,(841089/1000000)⟩, ⟨7,13,true,(800653/1000000)⟩, ⟨8,6,true,(64867/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1553/12500),(460477/1000000)), ((125851/1000000),(28921/62500)), ((538141/1000000),(170811/200000)), ((24607/50000),(849927/1000000)), ((464113/1000000),(5163/6250)), ((279851/500000),(841089/1000000)), ((158511/1000000),(85699/200000)), ((108621/500000),(99243/200000)), ((143797/250000),(5367/6250)), ((444499/1000000),(377917/500000)), ((209033/250000),1), ((124261/1000000),(120323/250000)), ((15053/62500),(31657/55000)), ((800653/1000000),1)]
def cutGroup5 : List Cut := [⟨26,8,false,(701/800)⟩, ⟨10,9,false,(377917/500000)⟩, ⟨27,7,true,(108621/500000)⟩, ⟨28,6,true,(158511/1000000)⟩, ⟨11,6,false,(85699/200000)⟩, ⟨12,8,true,(143797/250000)⟩, ⟨29,8,false,(5367/6250)⟩, ⟨13,7,false,(99243/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127711/1000000),(460477/1000000)), ((26073/200000),(85699/200000)), ((538141/1000000),(170811/200000)), ((24607/50000),(5163/6250)), ((24607/50000),(5163/6250)), ((279851/500000),(841089/1000000)), ((158511/1000000),(85699/200000)), ((108621/500000),(99243/200000)), ((143797/250000),(5367/6250)), ((222623/500000),(377917/500000)), ((209033/250000),1), ((127711/1000000),(120323/250000)), ((15053/62500),(31657/55000)), ((800653/1000000),1)]
def cutGroup6 : List Cut := [⟨14,9,true,(222623/500000)⟩, ⟨15,3,false,(841089/1000000)⟩, ⟨30,0,true,(127711/1000000)⟩, ⟨31,11,true,(127711/1000000)⟩, ⟨17,1,true,(26073/200000)⟩, ⟨18,1,false,(85699/200000)⟩, ⟨19,3,false,(5163/6250)⟩, ⟨19,4,true,(24607/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32127/250000),(219179/500000)), ((130511/1000000),(85699/200000)), ((276813/500000),(170811/200000)), ((248173/500000),(5163/6250)), ((24607/50000),(5163/6250)), ((279851/500000),(841089/1000000)), ((158511/1000000),(85699/200000)), ((108621/500000),(99243/200000)), ((143797/250000),(5367/6250)), ((113411/250000),(377917/500000)), ((209033/250000),1), ((128533/1000000),(91489/200000)), ((15053/62500),(31657/55000)), ((800653/1000000),1)]
def cutGroup7 : List Cut := [⟨20,2,true,(276813/500000)⟩, ⟨32,9,true,(113411/250000)⟩, ⟨21,0,true,(32127/250000)⟩, ⟨22,1,true,(130511/1000000)⟩, ⟨0,3,true,(248173/500000)⟩, ⟨0,11,false,(91489/200000)⟩, ⟨3,0,false,(219179/500000)⟩, ⟨23,11,true,(128533/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32127/250000),(219179/500000)), ((130511/1000000),(85699/200000)), ((276813/500000),(406643/500000)), ((248173/500000),(5163/6250)), ((253461/500000),(798471/1000000)), ((59497/100000),(821553/1000000)), ((158511/1000000),(85699/200000)), ((108621/500000),(99243/200000)), ((143797/250000),(5367/6250)), ((113411/250000),(377917/500000)), ((10739/12500),1), ((128533/1000000),(91489/200000)), ((27731/100000),(568859/1000000)), ((800653/1000000),1)]
def cutGroup8 : List Cut := [⟨24,5,true,(59497/100000)⟩, ⟨4,12,true,(27731/100000)⟩, ⟨5,2,false,(406643/500000)⟩, ⟨5,10,true,(10739/12500)⟩, ⟨6,4,false,(798471/1000000)⟩, ⟨7,4,true,(253461/500000)⟩, ⟨7,5,false,(821553/1000000)⟩, ⟨7,12,false,(568859/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32127/250000),(219179/500000)), ((130511/1000000),(85699/200000)), ((276813/500000),(406643/500000)), ((248173/500000),(5163/6250)), ((253461/500000),(798471/1000000)), ((59497/100000),(821553/1000000)), ((164883/1000000),(202573/500000)), ((221511/1000000),(237363/500000)), ((306209/500000),(208011/250000)), ((113411/250000),(732441/1000000)), ((10739/12500),1), ((128533/1000000),(91489/200000)), ((27731/100000),(568859/1000000)), ((85211/100000),1)]
def cutGroup9 : List Cut := [⟨7,13,true,(85211/100000)⟩, ⟨10,9,false,(732441/1000000)⟩, ⟨27,7,true,(221511/1000000)⟩, ⟨28,6,true,(164883/1000000)⟩, ⟨11,6,false,(202573/500000)⟩, ⟨12,8,true,(306209/500000)⟩, ⟨29,8,false,(208011/250000)⟩, ⟨13,7,false,(237363/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨15,3,false,(821553/1000000)⟩, ⟨30,0,true,(8513/62500)⟩, ⟨31,11,true,(8513/62500)⟩, ⟨17,1,true,(67849/500000)⟩, ⟨18,1,false,(202573/500000)⟩, ⟨19,3,false,(798471/1000000)⟩, ⟨20,2,true,(569023/1000000)⟩, ⟨32,9,true,(461019/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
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
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-268241160597/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((9316117687/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-896823623/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-86097411039/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((3232614253/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-155050312807/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-18494145141/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1751035487/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-56708430487/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-67198020337/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-36171401/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((88182508887/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-627241257/7812500000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-171487116751/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-60054882483/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((20640390993/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-16005967121/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
          [(1,[5, 10]), (-1,[0, 10])] ((137069/200000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (1,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (385669076451/500000000000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨146, false, (298118085297/500000000000)⟩, ⟨457, false, (122249585067/500000000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨139, false, (66785926781/100000000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨245, false, (42502903281/62500000000)⟩, ⟨123, false, (139168613541/250000000000)⟩, ⟨235, false, (169397/250000)⟩, ⟨234, false, (135258591987/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨48, false, (662263/1000000)⟩, ⟨14, false, (137069/200000)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨37, false, (60390673049/100000000000)⟩, ⟨13, false, (55738149367/100000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨27, false, (48387969487/100000000000)⟩, ⟨25, false, (11551263207/20000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (42235217777/125000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨139, true, (245212498241/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (176805839689/1000000000000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (62389218371/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (81321259287/250000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4457064291/12500000000)⟩, ⟨249, true, (376160959117/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (11989000977/125000000000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (91421107/781250000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (385669076451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((385669076451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (128340609033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((128340609033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (7205205469/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((7205205469/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (298118085297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((298118085297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (122249585067/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((122249585067/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (7559037561/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((7559037561/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (66785926781/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66785926781/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (153591793379/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((153591793379/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (91876958389/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((91876958389/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (404209405557/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((404209405557/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (480562847571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((480562847571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (539644906289/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((539644906289/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (96518034077/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((96518034077/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (1589332659/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((1589332659/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (29131333349/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((29131333349/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (99251681281/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((99251681281/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (204605204691/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((204605204691/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (42502903281/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((42502903281/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (139168613541/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((139168613541/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (169397/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((169397/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (135258591987/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((135258591987/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (53987/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((53987/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (137069/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((137069/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (53987/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((53987/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (662263/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((662263/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (137069/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((137069/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (170307531191/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((170307531191/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (60390673049/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((60390673049/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (55738149367/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((55738149367/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (10140850981/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((10140850981/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (365616430659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((365616430659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (238455451627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((238455451627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (48387969487/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((48387969487/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (11551263207/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((11551263207/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (292128170749/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((292128170749/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (42235217777/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-42235217777/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (47536943401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-47536943401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,9) false (245212498241/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-245212498241/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (518003737147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-518003737147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (176805839689/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-176805839689/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (2010783131/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2010783131/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (62389218371/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-62389218371/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (81321259287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-81321259287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4457064291/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4457064291/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (376160959117/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-376160959117/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (11989000977/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-11989000977/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (91421107/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-91421107/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (270900264921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-270900264921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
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
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 2 6 8 9
def clause : Clause := [[(-1,[268, 59]), (1,[689, 25]), (-1,[289, 56]), (-1,[269, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [[(-1,[125, 67]), (1,[156, 27]), (-1,[126, 57]), (-1,[256, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (-1,[37, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (-1,[479, 235]), (1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [[(-1,[145, 467]), (-1,[456, 147]), (1,[457, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 8 3 5 1 7
def clause : Clause := [[(-1,[135, 78]), (-1,[157, 38]), (1,[137, 58]), (-1,[357, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 5 2 1 7 9
def clause : Clause := [[(-1,[127, 359]), (-1,[179, 235]), (1,[279, 135]), (-1,[129, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (1,[278]), (-1,[248]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.supportPent (3,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.supportPent (7,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

namespace C129
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨0,2,6,7,8⟩
def clause : Clause := [[(1,[26, 78]), (-1,[27, 68]), (-1,[28, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (-1,[357, 569]), (1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(-1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 5 6 2 3 1 8
def clause : Clause := [[(-1,[123, 568]), (-1,[138, 256]), (1,[128, 356]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (1,[38, 257]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 5 7 3 6 8 9
def clause : Clause := [[(-1,[368, 579]), (-1,[689, 357]), (1,[389, 567]), (-1,[369, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (1,[268]), (-1,[258]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (1,[267, 369]), (-1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(1,[246, 689]), (-1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(1,[347, 167]), (-1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (1,[356, 29]), (-1,[56, 239]), (-1,[36, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 2 9 0 5 1 6
def clause : Clause := [[(-1,[15, 269]), (1,[156, 29]), (-1,[16, 259]), (-1,[56, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.supportPent (1,9,5,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C162

namespace C163
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(1,[134, 168]), (-1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(1,[16, 678]), (-1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(-1,[27, 578]), (1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (-1,[129, 379]), (1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 8 3 1 7 9
def clause : Clause := [[(1,[137, 89]), (-1,[179, 38]), (-1,[379, 18]), (-1,[139, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 2 1 3 4 7 9
def clause : Clause := [[(-1,[347, 129]), (-1,[479, 123]), (-1,[379, 124]), (1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 2 6 0 3 5 7
def clause : Clause := [[(1,[35, 267]), (-1,[357, 26]), (-1,[57, 236]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (-1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [[(-1,[157, 269]), (1,[179, 256]), (-1,[579, 126]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [[(1,[137, 289]), (-1,[179, 238]), (-1,[379, 128]), (-1,[139, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.2
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C128.terms (by
      have h := p.upper_area.1
      norm_num [C128.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 84, 55], ⟨34, true, (72561/200000)⟩⟩, ⟨.polynomial 1, [84, 78, 44], ⟨14, true, (35239/125000)⟩⟩, ⟨.polynomial 2, [13, 65, 61], ⟨169, false, (70729/200000)⟩⟩, ⟨.polynomial 3, [11, 55, 40], ⟨378, false, (54677/200000)⟩⟩, ⟨.polynomial 4, [99, 84, 98, 90, 33], ⟨28, true, (599/5000)⟩⟩, ⟨.polynomial 5, [90, 78, 89, 85, 29], ⟨56, true, (34159/250000)⟩⟩, ⟨.polynomial 6, [86, 81, 85, 82, 27], ⟨15, true, (104757/1000000)⟩⟩, ⟨.polynomial 7, [78, 74, 76, 75, 19], ⟨234, true, (117191/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (117191/1000000)⟩, ⟨15, true, (104757/1000000)⟩, ⟨56, true, (34159/250000)⟩, ⟨28, true, (599/5000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨14, true, (35239/125000)⟩, ⟨34, true, (72561/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 69, 79, 74, 24], ⟨239, true, (168183/1000000)⟩⟩, ⟨.polynomial 9, [77, 68, 75, 72, 20], ⟨246, true, (92213/500000)⟩⟩, ⟨.polynomial 10, [73, 68, 72, 69, 21], ⟨268, true, (109817/1000000)⟩⟩, ⟨.polynomial 11, [82, 65, 80, 67, 18], ⟨234, true, (24031/200000)⟩⟩, ⟨.polynomial 12, [83, 63, 81, 65, 19], ⟨235, true, (102557/500000)⟩⟩, ⟨.polynomial 12, [84, 64, 82, 66, 32], ⟨138, true, (23247/125000)⟩⟩, ⟨.polynomial 13, [13, 57, 97, 70, 39], ⟨347, true, (119083/1000000)⟩⟩, ⟨.polynomial 14, [83, 57, 5, 58, 18], ⟨247, true, (27403/200000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (27403/200000)⟩, ⟨347, true, (119083/1000000)⟩, ⟨138, true, (23247/125000)⟩, ⟨235, true, (102557/500000)⟩, ⟨234, true, (24031/200000)⟩, ⟨268, true, (109817/1000000)⟩, ⟨246, true, (92213/500000)⟩, ⟨239, true, (168183/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [105, 53, 96, 68, 24], ⟨57, true, (250181/1000000)⟩⟩, ⟨.polynomial 16, [97, 62, 96, 63, 43], ⟨589, true, (107439/1000000)⟩⟩, ⟨.polynomial 17, [11, 0, 98, 56, 18], ⟨59, true, (49133/500000)⟩⟩, ⟨.polynomial 18, [76, 57, 72, 64, 24], ⟨359, true, (153213/1000000)⟩⟩, ⟨.polynomial 19, [73, 57, 72, 59, 28], ⟨157, true, (173269/1000000)⟩⟩, ⟨.polynomial 20, [89, 59, 82, 69, 35], ⟨149, true, (80733/500000)⟩⟩, ⟨.polynomial 21, [84, 60, 83, 61, 36], ⟨189, true, (85489/500000)⟩⟩, ⟨.polynomial 22, [106, 2, 6, 66, 27], ⟨17, true, (161067/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (161067/1000000)⟩, ⟨189, true, (85489/500000)⟩, ⟨149, true, (80733/500000)⟩, ⟨157, true, (173269/1000000)⟩, ⟨359, true, (153213/1000000)⟩, ⟨59, true, (49133/500000)⟩, ⟨589, true, (107439/1000000)⟩, ⟨57, true, (250181/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [19, 75, 104, 93, 37], ⟨38, true, (12039/100000)⟩⟩, ⟨.polynomial 24, [91, 63, 86, 70, 27], ⟨259, true, (13213/100000)⟩⟩, ⟨.polynomial 25, [89, 107, 85, 24, 87, 110, 60], ⟨169, true, (66847/500000)⟩⟩, ⟨.polynomial 26, [79, 109, 64, 26, 78, 110, 53], ⟨378, true, (62853/500000)⟩⟩, ⟨.polynomial 27, [80, 109, 64, 27, 8, 111, 54], ⟨379, true, (54267/500000)⟩⟩, ⟨.polynomial 28, [18, 10, 87, 23, 88, 109, 62], ⟨689, true, (204231/1000000)⟩⟩, ⟨.polynomial 29, [95, 104, 93, 13, 94, 6, 62], ⟨156, true, (147571/1000000)⟩⟩, ⟨.polynomial 30, [84, 104, 0, 6, 81, 111, 53], ⟨356, true, (190389/1000000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (190389/1000000)⟩, ⟨156, true, (147571/1000000)⟩, ⟨689, true, (204231/1000000)⟩, ⟨379, true, (54267/500000)⟩, ⟨378, true, (62853/500000)⟩, ⟨169, true, (66847/500000)⟩, ⟨259, true, (13213/100000)⟩, ⟨38, true, (12039/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [85, 16, 11, 20, 84, 100, 49], ⟨137, true, (229889/1000000)⟩⟩, ⟨.polynomial 32, [117, 94, 74, 126, 114, 96, 49], ⟨69, true, (95111/1000000)⟩⟩, ⟨.polynomial 33, [87, 93, 72, 104, 14, 97, 40], ⟨256, true, (106417/1000000)⟩⟩, ⟨.polynomial 34, [34, 94, 119, 26, 123, 101, 66], ⟨346, true, (88449/500000)⟩⟩, ⟨.polynomial 35, [88, 126, 19, 27, 123, 10, 65], ⟨279, true, (16161/125000)⟩⟩, ⟨.polynomial 36, [121, 95, 110, 103, 119, 96, 68], ⟨468, true, (18859/100000)⟩⟩, ⟨.polynomial 37, [112, 96, 110, 97, 111, 1, 69], ⟨678, true, (140449/1000000)⟩⟩, ⟨.polynomial 38, [37, 91, 82, 128, 122, 92, 49], ⟨17, true, (259653/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (259653/1000000)⟩, ⟨678, true, (140449/1000000)⟩, ⟨468, true, (18859/100000)⟩, ⟨279, true, (16161/125000)⟩, ⟨346, true, (88449/500000)⟩, ⟨256, true, (106417/1000000)⟩, ⟨69, true, (95111/1000000)⟩, ⟨137, true, (229889/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (259653/1000000)⟩, ⟨678, true, (140449/1000000)⟩, ⟨468, true, (18859/100000)⟩, ⟨346, true, (88449/500000)⟩, ⟨256, true, (106417/1000000)⟩, ⟨69, true, (95111/1000000)⟩, ⟨137, true, (229889/1000000)⟩, ⟨356, true, (190389/1000000)⟩, ⟨156, true, (147571/1000000)⟩, ⟨689, true, (204231/1000000)⟩, ⟨379, true, (54267/500000)⟩, ⟨378, true, (62853/500000)⟩, ⟨169, true, (66847/500000)⟩, ⟨259, true, (13213/100000)⟩, ⟨38, true, (12039/100000)⟩, ⟨189, true, (85489/500000)⟩, ⟨149, true, (80733/500000)⟩, ⟨157, true, (173269/1000000)⟩, ⟨359, true, (153213/1000000)⟩, ⟨59, true, (49133/500000)⟩, ⟨57, true, (250181/1000000)⟩, ⟨247, true, (27403/200000)⟩, ⟨347, true, (119083/1000000)⟩, ⟨138, true, (23247/125000)⟩, ⟨235, true, (102557/500000)⟩, ⟨234, true, (24031/200000)⟩, ⟨246, true, (92213/500000)⟩, ⟨239, true, (168183/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨139, false, (66785926781/100000000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨245, false, (42502903281/62500000000)⟩, ⟨123, false, (139168613541/250000000000)⟩, ⟨234, false, (135258591987/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨48, false, (662263/1000000)⟩, ⟨14, false, (137069/200000)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨37, false, (60390673049/100000000000)⟩, ⟨13, false, (55738149367/100000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨139, true, (245212498241/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (4457064291/12500000000)⟩, ⟨249, true, (376160959117/1000000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 36, 37, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 100, 103, 105, 106, 108, 109, 111, 113, 114, 118, 120, 121, 123, 124, 128, 129, 131, 132, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 18, 63, 95, 91, 75, 37], ⟨79, true, (94247/500000)⟩⟩, ⟨.polynomial 40, [22, 19, 64, 25, 84, 76, 38], ⟨279, true, (156173/1000000)⟩⟩, ⟨.polynomial 41, [69, 77, 67, 78, 68, 9, 39], ⟨167, true, (191083/1000000)⟩⟩, ⟨.polynomial 42, [68, 21, 66, 10, 67, 78, 40], ⟨679, true, (120487/1000000)⟩⟩, ⟨.polynomial 43, [29, 21, 88, 79, 90, 74, 40], ⟨257, true, (68843/500000)⟩⟩, ⟨.polynomial 44, [79, 94, 95, 78, 19, 13, 60], ⟨168, true, (133439/1000000)⟩⟩, ⟨.polynomial 45, [31, 3, 84, 86, 92, 71, 49], ⟨367, true, (118251/1000000)⟩⟩, ⟨.polynomial 46, [32, 19, 85, 86, 93, 71, 50], ⟨369, true, (173233/1000000)⟩⟩]
def state5 : List Endpoint := [⟨369, true, (173233/1000000)⟩, ⟨367, true, (118251/1000000)⟩, ⟨168, true, (133439/1000000)⟩, ⟨257, true, (68843/500000)⟩, ⟨679, true, (120487/1000000)⟩, ⟨167, true, (191083/1000000)⟩, ⟨279, true, (156173/1000000)⟩, ⟨79, true, (94247/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [105, 101, 34], ⟨24, true, (185213/500000)⟩⟩, ⟨.polynomial 48, [106, 14, 88], ⟨29, true, (281111/1000000)⟩⟩, ⟨.polynomial 49, [104, 103, 13], ⟨34, true, (181449/500000)⟩⟩, ⟨.polynomial 50, [105, 99, 4], ⟨37, true, (304251/1000000)⟩⟩, ⟨.polynomial 51, [106, 17, 4], ⟨39, true, (5646/15625)⟩⟩, ⟨.polynomial 52, [105, 33, 83], ⟨45, true, (436181/1000000)⟩⟩, ⟨.polynomial 53, [106, 14, 80], ⟨14, true, (445653/1000000)⟩⟩, ⟨.polynomial 54, [108, 102, 17], ⟨48, true, (37459/100000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (37459/100000)⟩, ⟨14, true, (445653/1000000)⟩, ⟨45, true, (436181/1000000)⟩, ⟨39, true, (5646/15625)⟩, ⟨37, true, (304251/1000000)⟩, ⟨34, true, (181449/500000)⟩, ⟨29, true, (281111/1000000)⟩, ⟨24, true, (185213/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [108, 15, 79], ⟨49, true, (187247/500000)⟩⟩, ⟨.polynomial 56, [37, 66, 78], ⟨78, false, (520611/1000000)⟩⟩, ⟨.polynomial 57, [107, 105, 12], ⟨18, true, (319439/1000000)⟩⟩, ⟨.polynomial 58, [107, 106, 20], ⟨78, true, (326449/1000000)⟩⟩, ⟨.polynomial 59, [107, 25, 29], ⟨89, true, (196171/500000)⟩⟩, ⟨.polynomial 60, [64, 42, 87], ⟨127, false, (294203/500000)⟩⟩, ⟨.polynomial 61, [43, 20, 85], ⟨249, true, (96547/250000)⟩⟩, ⟨.polynomial 62, [104, 102, 35], ⟨129, true, (159847/500000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (159847/500000)⟩, ⟨249, true, (96547/250000)⟩, ⟨127, false, (294203/500000)⟩, ⟨89, true, (196171/500000)⟩, ⟨78, true, (326449/1000000)⟩, ⟨18, true, (319439/1000000)⟩, ⟨78, false, (520611/1000000)⟩, ⟨49, true, (187247/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [46, 99, 94], ⟨345, true, (305083/1000000)⟩⟩, ⟨.polynomial 64, [47, 35, 88], ⟨349, true, (320617/1000000)⟩⟩, ⟨.polynomial 65, [101, 37, 87], ⟨358, true, (155853/500000)⟩⟩, ⟨.polynomial 66, [93, 92, 24], ⟨146, true, (377083/1000000)⟩⟩, ⟨.polynomial 67, [93, 91, 24], ⟨469, true, (306487/1000000)⟩⟩, ⟨.polynomial 68, [46, 90, 88], ⟨158, true, (359269/1000000)⟩⟩, ⟨.polynomial 69, [14, 88], ⟨248, true, (160653/1000000)⟩⟩, ⟨.polynomial 70, [127, 13], ⟨28, true, (27403/200000)⟩⟩]
def state8 : List Endpoint := [⟨28, true, (27403/200000)⟩, ⟨248, true, (160653/1000000)⟩, ⟨158, true, (359269/1000000)⟩, ⟨469, true, (306487/1000000)⟩, ⟨146, true, (377083/1000000)⟩, ⟨358, true, (155853/500000)⟩, ⟨349, true, (320617/1000000)⟩, ⟨345, true, (305083/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [17, 84], ⟨15, true, (74443/500000)⟩⟩, ⟨.polynomial 72, [119, 11], ⟨237, true, (4741/40000)⟩⟩, ⟨.polynomial 73, [9], ⟨135, false, (694917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [93, 61, 128, 132, 25, 18], ⟨69, true, (104357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 115, 0, 133, 131, 60, 54], ⟨356, true, (120173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [94, 116, 1, 134, 25, 3, 47], ⟨367, true, (74443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [95, 117, 2, 135, 58, 33, 98], ⟨567, true, (133429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [92, 1, 127, 133, 6, 115, 56], ⟨156, true, (52371/250000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (52371/250000)⟩, ⟨567, true, (133429/1000000)⟩, ⟨367, true, (74443/500000)⟩, ⟨356, true, (120173/500000)⟩, ⟨69, true, (104357/1000000)⟩, ⟨135, false, (694917/1000000)⟩, ⟨237, true, (4741/40000)⟩, ⟨15, true, (74443/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨156, true, (52371/250000)⟩, ⟨567, true, (133429/1000000)⟩, ⟨356, true, (120173/500000)⟩, ⟨135, false, (694917/1000000)⟩, ⟨15, true, (74443/500000)⟩, ⟨28, true, (27403/200000)⟩, ⟨248, true, (160653/1000000)⟩, ⟨158, true, (359269/1000000)⟩, ⟨469, true, (306487/1000000)⟩, ⟨146, true, (377083/1000000)⟩, ⟨358, true, (155853/500000)⟩, ⟨349, true, (320617/1000000)⟩, ⟨129, true, (159847/500000)⟩, ⟨249, true, (96547/250000)⟩, ⟨89, true, (196171/500000)⟩, ⟨78, true, (326449/1000000)⟩, ⟨18, true, (319439/1000000)⟩, ⟨78, false, (520611/1000000)⟩, ⟨49, true, (187247/500000)⟩, ⟨48, true, (37459/100000)⟩, ⟨14, true, (445653/1000000)⟩, ⟨45, true, (436181/1000000)⟩, ⟨39, true, (5646/15625)⟩, ⟨34, true, (181449/500000)⟩, ⟨24, true, (185213/500000)⟩, ⟨369, true, (173233/1000000)⟩, ⟨168, true, (133439/1000000)⟩, ⟨257, true, (68843/500000)⟩, ⟨167, true, (191083/1000000)⟩, ⟨17, true, (259653/1000000)⟩, ⟨678, true, (140449/1000000)⟩, ⟨468, true, (18859/100000)⟩, ⟨256, true, (106417/1000000)⟩, ⟨137, true, (229889/1000000)⟩, ⟨259, true, (13213/100000)⟩, ⟨38, true, (12039/100000)⟩, ⟨189, true, (85489/500000)⟩, ⟨149, true, (80733/500000)⟩, ⟨359, true, (153213/1000000)⟩, ⟨59, true, (49133/500000)⟩, ⟨57, true, (250181/1000000)⟩, ⟨138, true, (23247/125000)⟩, ⟨234, true, (24031/200000)⟩, ⟨246, true, (92213/500000)⟩, ⟨239, true, (168183/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨139, false, (66785926781/100000000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨245, false, (42502903281/62500000000)⟩, ⟨123, false, (139168613541/250000000000)⟩, ⟨234, false, (135258591987/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨48, false, (662263/1000000)⟩, ⟨14, false, (137069/200000)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨13, false, (55738149367/100000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨139, true, (245212498241/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (4457064291/12500000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 34, 35, 37, 40, 41, 42, 44, 46, 53, 54, 55, 56, 58, 59, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 124, 125, 126, 127, 128, 130, 132, 133, 134, 135, 137, 138, 139] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [68, 80, 29, 100, 24, 94], ⟨247, true, (3611/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [69, 81, 30, 101, 24, 91], ⟨347, true, (14887/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [69, 33, 99, 103, 22, 18], ⟨16, true, (1343/12500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [70, 34, 100, 104, 21, 17], ⟨69, true, (26921/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [70, 80, 19, 44, 70], ⟨57, false, (444343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 31, 102, 2, 111, 101, 100], ⟨236, true, (118239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [23, 36, 103, 104, 46, 105], ⟨56, true, (21083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [24, 37, 104, 105, 78, 94, 17], ⟨356, false, (44913/100000)⟩⟩]
def state10 : List Endpoint := [⟨356, false, (44913/100000)⟩, ⟨56, true, (21083/125000)⟩, ⟨236, true, (118239/1000000)⟩, ⟨57, false, (444343/1000000)⟩, ⟨69, true, (26921/250000)⟩, ⟨16, true, (1343/12500)⟩, ⟨347, true, (14887/125000)⟩, ⟨247, true, (3611/25000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [69, 91, 35, 7, 103, 97, 18], ⟨378, true, (34863/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [69, 18, 101, 52, 69], ⟨246, false, (174169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [70, 19, 102, 53, 44, 91, 87], ⟨569, true, (27757/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [71, 20, 103, 54, 23, 48], ⟨169, true, (33129/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [70, 12, 104, 44, 107, 22, 53], ⟨368, true, (134513/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [68, 1, 104, 105, 107, 26], ⟨246, true, (93077/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [69, 2, 105, 106, 56, 104, 25], ⟨346, true, (111353/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [70, 3, 106, 107, 75, 52], ⟨146, false, (508509/1000000)⟩⟩]
def state11 : List Endpoint := [⟨146, false, (508509/1000000)⟩, ⟨346, true, (111353/500000)⟩, ⟨246, true, (93077/500000)⟩, ⟨368, true, (134513/1000000)⟩, ⟨169, true, (33129/200000)⟩, ⟨569, true, (27757/250000)⟩, ⟨246, false, (174169/500000)⟩, ⟨378, true, (34863/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 99, 103, 14, 10, 2, 48], ⟨267, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [71, 100, 104, 15, 61, 30, 51], ⟨279, true, (188273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [72, 101, 105, 16, 43, 26, 7], ⟨679, true, (160891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 99, 52, 17, 57, 100, 96], ⟨579, true, (49963/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [72, 96, 11, 107, 55, 86], ⟨78, false, (6121/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [73, 97, 12, 108, 43, 60, 35], ⟨79, true, (105529/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,8, true⟩, [74, 98, 13, 109, 117, 79], ⟨278, false, (232719/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [75, 99, 14, 110, 111, 30], ⟨157, true, (177599/1000000)⟩⟩]
def state12 : List Endpoint := [⟨157, true, (177599/1000000)⟩, ⟨278, false, (232719/500000)⟩, ⟨79, true, (105529/500000)⟩, ⟨78, false, (6121/12500)⟩, ⟨579, true, (49963/500000)⟩, ⟨679, true, (160891/1000000)⟩, ⟨279, true, (188273/1000000)⟩, ⟨267, true, (24827/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [76, 100, 15, 111, 109, 101, 60], ⟨179, true, (349/2500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [9, 53, 104, 105, 67, 121, 19], ⟨237, true, (3709/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [10, 54, 105, 106, 120, 12], ⟨247, true, (160969/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [11, 55, 106, 107, 88, 120, 59], ⟨257, false, (346629/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [12, 56, 107, 108, 118, 13], ⟨347, true, (134873/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [13, 57, 108, 109, 13], ⟨167, false, (322509/1000000)⟩⟩, ⟨.polynomial 74, [134, 23, 62], ⟨25, true, (368081/1000000)⟩⟩, ⟨.polynomial 75, [135, 129, 14], ⟨27, true, (62027/200000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (62027/200000)⟩, ⟨25, true, (368081/1000000)⟩, ⟨167, false, (322509/1000000)⟩, ⟨347, true, (134873/1000000)⟩, ⟨257, false, (346629/1000000)⟩, ⟨247, true, (160969/1000000)⟩, ⟨237, true, (3709/25000)⟩, ⟨179, true, (349/2500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨27, true, (62027/200000)⟩, ⟨25, true, (368081/1000000)⟩, ⟨167, false, (322509/1000000)⟩, ⟨347, true, (134873/1000000)⟩, ⟨257, false, (346629/1000000)⟩, ⟨247, true, (160969/1000000)⟩, ⟨237, true, (3709/25000)⟩, ⟨179, true, (349/2500)⟩, ⟨157, true, (177599/1000000)⟩, ⟨278, false, (232719/500000)⟩, ⟨79, true, (105529/500000)⟩, ⟨78, false, (6121/12500)⟩, ⟨579, true, (49963/500000)⟩, ⟨679, true, (160891/1000000)⟩, ⟨279, true, (188273/1000000)⟩, ⟨267, true, (24827/200000)⟩, ⟨146, false, (508509/1000000)⟩, ⟨346, true, (111353/500000)⟩, ⟨368, true, (134513/1000000)⟩, ⟨169, true, (33129/200000)⟩, ⟨569, true, (27757/250000)⟩, ⟨246, false, (174169/500000)⟩, ⟨378, true, (34863/250000)⟩, ⟨356, false, (44913/100000)⟩, ⟨236, true, (118239/1000000)⟩, ⟨57, false, (444343/1000000)⟩, ⟨69, true, (26921/250000)⟩, ⟨16, true, (1343/12500)⟩, ⟨156, true, (52371/250000)⟩, ⟨567, true, (133429/1000000)⟩, ⟨356, true, (120173/500000)⟩, ⟨135, false, (694917/1000000)⟩, ⟨15, true, (74443/500000)⟩, ⟨28, true, (27403/200000)⟩, ⟨248, true, (160653/1000000)⟩, ⟨146, true, (377083/1000000)⟩, ⟨78, true, (326449/1000000)⟩, ⟨48, true, (37459/100000)⟩, ⟨14, true, (445653/1000000)⟩, ⟨45, true, (436181/1000000)⟩, ⟨168, true, (133439/1000000)⟩, ⟨167, true, (191083/1000000)⟩, ⟨17, true, (259653/1000000)⟩, ⟨256, true, (106417/1000000)⟩, ⟨57, true, (250181/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨139, false, (66785926781/100000000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨123, false, (139168613541/250000000000)⟩, ⟨234, false, (135258591987/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨13, false, (55738149367/100000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 41, 47, 51, 52, 53, 58, 60, 61, 64, 72, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [98, 26, 87], ⟨29, true, (73421/250000)⟩⟩, ⟨.polynomial 0, [97, 96, 18], ⟨34, true, (204353/500000)⟩⟩, ⟨.polynomial 77, [96, 12, 77], ⟨49, true, (198529/500000)⟩⟩, ⟨.polynomial 78, [30, 94, 43], ⟨18, true, (333879/1000000)⟩⟩, ⟨.polynomial 79, [28, 92, 86], ⟨123, true, (304239/1000000)⟩⟩, ⟨.polynomial 80, [10, 19, 80], ⟨249, true, (221121/500000)⟩⟩, ⟨.polynomial 81, [49, 94, 34], ⟨125, true, (408901/1000000)⟩⟩, ⟨.polynomial 82, [95, 22, 48], ⟨127, true, (204109/500000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (204109/500000)⟩, ⟨125, true, (408901/1000000)⟩, ⟨249, true, (221121/500000)⟩, ⟨123, true, (304239/1000000)⟩, ⟨18, true, (333879/1000000)⟩, ⟨49, true, (198529/500000)⟩, ⟨34, true, (204353/500000)⟩, ⟨29, true, (73421/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [96, 95, 27], ⟨129, true, (70329/200000)⟩⟩, ⟨.polynomial 83, [12, 92, 89], ⟨345, true, (320873/1000000)⟩⟩, ⟨.polynomial 3, [93, 32, 83], ⟨358, true, (81363/250000)⟩⟩, ⟨.polynomial 84, [91, 87, 40], ⟨456, true, (319429/1000000)⟩⟩, ⟨.polynomial 85, [88, 87, 25], ⟨469, true, (346891/1000000)⟩⟩, ⟨.polynomial 86, [21, 86, 85], ⟨158, true, (363599/1000000)⟩⟩, ⟨.polynomial 87, [56, 105, 10, 106, 25], ⟨16, true, (112723/1000000)⟩⟩, ⟨.polynomial 7, [10, 49, 105, 104, 71], ⟨234, true, (18361/125000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (18361/125000)⟩, ⟨16, true, (112723/1000000)⟩, ⟨158, true, (363599/1000000)⟩, ⟨469, true, (346891/1000000)⟩, ⟨456, true, (319429/1000000)⟩, ⟨358, true, (81363/250000)⟩, ⟨345, true, (320873/1000000)⟩, ⟨129, true, (70329/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 8, [0, 7, 11, 10, 76], ⟨239, true, (22751/100000)⟩⟩, ⟨.polynomial 9, [106, 104, 11, 105, 72], ⟨246, true, (97907/500000)⟩⟩, ⟨.polynomial 12, [13, 7, 108, 102, 69], ⟨235, true, (239579/1000000)⟩⟩, ⟨.polynomial 88, [103, 37, 8, 101, 42], ⟨138, true, (22253/100000)⟩⟩, ⟨.polynomial 14, [109, 96, 2, 97, 36], ⟨247, true, (32547/200000)⟩⟩, ⟨.polynomial 89, [102, 97, 9, 98, 37], ⟨457, true, (18639/200000)⟩⟩, ⟨.polynomial 90, [61, 96, 54, 100, 71], ⟨59, true, (112471/1000000)⟩⟩, ⟨.polynomial 18, [13, 97, 107, 101, 72], ⟨359, true, (80631/500000)⟩⟩]
def state16 : List Endpoint := [⟨359, true, (80631/500000)⟩, ⟨59, true, (112471/1000000)⟩, ⟨457, true, (18639/200000)⟩, ⟨247, true, (32547/200000)⟩, ⟨138, true, (22253/100000)⟩, ⟨235, true, (239579/1000000)⟩, ⟨246, true, (97907/500000)⟩, ⟨239, true, (22751/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [108, 97, 107, 10, 76], ⟨157, true, (7139/40000)⟩⟩, ⟨.polynomial 20, [114, 99, 16, 106, 83], ⟨149, true, (180433/1000000)⟩⟩, ⟨.polynomial 91, [114, 13, 113, 61, 47], ⟨169, true, (24161/125000)⟩⟩, ⟨.polynomial 23, [60, 16, 120, 117, 84], ⟨38, true, (67057/500000)⟩⟩, ⟨.polynomial 24, [22, 102, 19, 106, 76], ⟨259, true, (40027/250000)⟩⟩, ⟨.polynomial 92, [22, 124, 117, 68, 72, 67, 100], ⟨156, true, (215689/1000000)⟩⟩, ⟨.polynomial 26, [113, 67, 103, 28, 19, 124, 96], ⟨378, true, (151363/1000000)⟩⟩, ⟨.polynomial 27, [114, 28, 43, 29, 7, 125, 97], ⟨379, true, (136171/1000000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (136171/1000000)⟩, ⟨378, true, (151363/1000000)⟩, ⟨156, true, (215689/1000000)⟩, ⟨259, true, (40027/250000)⟩, ⟨38, true, (67057/500000)⟩, ⟨169, true, (24161/125000)⟩, ⟨149, true, (180433/1000000)⟩, ⟨157, true, (7139/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [27, 125, 12, 33, 122, 64, 100], ⟨128, true, (378293/1000000)⟩⟩, ⟨.polynomial 94, [107, 33, 24, 77, 4, 75, 91], ⟨79, true, (54371/250000)⟩⟩, ⟨.polynomial 95, [118, 70, 9, 6, 117, 30, 99], ⟨137, true, (8107/31250)⟩⟩, ⟨.polynomial 32, [130, 26, 22, 134, 32, 123, 95], ⟨69, true, (7781/62500)⟩⟩, ⟨.polynomial 33, [120, 123, 110, 60, 12, 124, 86], ⟨256, true, (111053/1000000)⟩⟩, ⟨.polynomial 96, [26, 36, 130, 20, 9, 8, 105], ⟨289, true, (338907/1000000)⟩⟩, ⟨.polynomial 36, [133, 0, 129, 32, 75, 125, 108], ⟨468, true, (112687/500000)⟩⟩, ⟨.polynomial 37, [131, 1, 75, 126, 130, 53, 109], ⟨678, true, (166461/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (166461/1000000)⟩, ⟨468, true, (112687/500000)⟩, ⟨289, true, (338907/1000000)⟩, ⟨256, true, (111053/1000000)⟩, ⟨69, true, (7781/62500)⟩, ⟨137, true, (8107/31250)⟩, ⟨79, true, (54371/250000)⟩, ⟨128, true, (378293/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨678, true, (166461/1000000)⟩, ⟨468, true, (112687/500000)⟩, ⟨256, true, (111053/1000000)⟩, ⟨69, true, (7781/62500)⟩, ⟨137, true, (8107/31250)⟩, ⟨79, true, (54371/250000)⟩, ⟨128, true, (378293/1000000)⟩, ⟨379, true, (136171/1000000)⟩, ⟨378, true, (151363/1000000)⟩, ⟨156, true, (215689/1000000)⟩, ⟨259, true, (40027/250000)⟩, ⟨38, true, (67057/500000)⟩, ⟨169, true, (24161/125000)⟩, ⟨149, true, (180433/1000000)⟩, ⟨157, true, (7139/40000)⟩, ⟨359, true, (80631/500000)⟩, ⟨59, true, (112471/1000000)⟩, ⟨457, true, (18639/200000)⟩, ⟨247, true, (32547/200000)⟩, ⟨235, true, (239579/1000000)⟩, ⟨246, true, (97907/500000)⟩, ⟨239, true, (22751/100000)⟩, ⟨234, true, (18361/125000)⟩, ⟨16, true, (112723/1000000)⟩, ⟨158, true, (363599/1000000)⟩, ⟨469, true, (346891/1000000)⟩, ⟨358, true, (81363/250000)⟩, ⟨129, true, (70329/200000)⟩, ⟨127, true, (204109/500000)⟩, ⟨123, true, (304239/1000000)⟩, ⟨27, true, (62027/200000)⟩, ⟨167, false, (322509/1000000)⟩, ⟨347, true, (134873/1000000)⟩, ⟨257, false, (346629/1000000)⟩, ⟨237, true, (3709/25000)⟩, ⟨179, true, (349/2500)⟩, ⟨278, false, (232719/500000)⟩, ⟨78, false, (6121/12500)⟩, ⟨579, true, (49963/500000)⟩, ⟨267, true, (24827/200000)⟩, ⟨569, true, (27757/250000)⟩, ⟨57, false, (444343/1000000)⟩, ⟨567, true, (133429/1000000)⟩, ⟨356, true, (120173/500000)⟩, ⟨135, false, (694917/1000000)⟩, ⟨146, true, (377083/1000000)⟩, ⟨14, true, (445653/1000000)⟩, ⟨57, true, (250181/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨123, false, (139168613541/250000000000)⟩, ⟨234, false, (135258591987/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨13, false, (55738149367/100000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 35, 40, 42, 43, 44, 46, 47, 49, 51, 52, 55, 60, 65, 69, 70, 71, 75, 78, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [46, 84, 79, 98, 95, 85, 56], ⟨17, true, (14567/50000)⟩⟩, ⟨.polynomial 97, [29, 16, 36, 20, 28, 85, 45], ⟨279, true, (189919/1000000)⟩⟩, ⟨.polynomial 41, [47, 86, 80, 87, 81, 45, 58], ⟨167, true, (54933/250000)⟩⟩, ⟨.polynomial 41, [48, 87, 81, 88, 82, 46, 34], ⟨345, true, (327417/1000000)⟩⟩, ⟨.polynomial 43, [26, 18, 94, 88, 33, 21, 59], ⟨257, true, (73669/500000)⟩⟩, ⟨.polynomial 98, [34, 80, 11, 89, 96, 19, 38], ⟨138, true, (115503/500000)⟩⟩, ⟨.polynomial 44, [32, 29, 100, 89, 17, 15, 76], ⟨168, true, (160433/1000000)⟩⟩, ⟨.polynomial 45, [29, 4, 94, 46, 36, 85, 69], ⟨367, true, (30417/200000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (30417/200000)⟩, ⟨168, true, (160433/1000000)⟩, ⟨138, true, (115503/500000)⟩, ⟨257, true, (73669/500000)⟩, ⟨345, true, (327417/1000000)⟩, ⟨167, true, (54933/250000)⟩, ⟨279, true, (189919/1000000)⟩, ⟨17, true, (14567/50000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [30, 20, 95, 96, 37, 33, 70], ⟨369, true, (222137/1000000)⟩⟩, ⟨.polynomial 99, [33, 0, 3, 49, 35, 21, 53], ⟨689, true, (243659/1000000)⟩⟩, ⟨.polynomial 50, [107, 103, 2], ⟨37, true, (67617/200000)⟩⟩, ⟨.polynomial 51, [108, 14, 2], ⟨39, true, (439633/1000000)⟩⟩, ⟨.polynomial 53, [107, 11, 91], ⟨14, true, (23867/50000)⟩⟩, ⟨.polynomial 54, [109, 105, 14], ⟨48, true, (205687/500000)⟩⟩, ⟨.polynomial 100, [109, 51, 64], ⟨48, false, (326681/500000)⟩⟩, ⟨.polynomial 57, [38, 107, 8], ⟨18, true, (91539/250000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (91539/250000)⟩, ⟨48, false, (326681/500000)⟩, ⟨48, true, (205687/500000)⟩, ⟨14, true, (23867/50000)⟩, ⟨39, true, (439633/1000000)⟩, ⟨37, true, (67617/200000)⟩, ⟨689, true, (243659/1000000)⟩, ⟨369, true, (222137/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [109, 108, 16], ⟨78, true, (352461/1000000)⟩⟩, ⟨.polynomial 59, [109, 20, 7], ⟨89, true, (92231/200000)⟩⟩, ⟨.polynomial 60, [80, 36, 97], ⟨127, false, (281343/500000)⟩⟩, ⟨.polynomial 61, [37, 17, 96], ⟨249, true, (222827/500000)⟩⟩, ⟨.polynomial 101, [22, 109, 29], ⟨125, true, (209871/500000)⟩⟩, ⟨.polynomial 62, [110, 109, 33], ⟨129, true, (47411/125000)⟩⟩, ⟨.polynomial 64, [54, 29, 99], ⟨349, true, (91011/250000)⟩⟩, ⟨.polynomial 65, [107, 31, 98], ⟨358, true, (337363/1000000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (337363/1000000)⟩, ⟨349, true, (91011/250000)⟩, ⟨129, true, (47411/125000)⟩, ⟨125, true, (209871/500000)⟩, ⟨249, true, (222827/500000)⟩, ⟨127, false, (281343/500000)⟩, ⟨89, true, (92231/200000)⟩, ⟨78, true, (352461/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [108, 78, 32], ⟨578, false, (107511/500000)⟩⟩, ⟨.polynomial 102, [42, 103, 67], ⟨456, true, (39953/125000)⟩⟩, ⟨.polynomial 66, [105, 104, 23], ⟨146, true, (101433/250000)⟩⟩, ⟨.polynomial 68, [41, 102, 101], ⟨158, true, (14579/40000)⟩⟩, ⟨.polynomial 69, [14, 101], ⟨248, true, (176429/1000000)⟩⟩, ⟨.polynomial 70, [59, 66], ⟨28, true, (80841/500000)⟩⟩, ⟨.polynomial 103, [29, 71], ⟨15, true, (32959/200000)⟩⟩, ⟨.polynomial 104, [9, 12], ⟨179, true, (85333/500000)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (85333/500000)⟩, ⟨15, true, (32959/200000)⟩, ⟨28, true, (80841/500000)⟩, ⟨248, true, (176429/1000000)⟩, ⟨158, true, (14579/40000)⟩, ⟨146, true, (101433/250000)⟩, ⟨456, true, (39953/125000)⟩, ⟨578, false, (107511/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [28], ⟨135, false, (672583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [105, 121, 36, 132, 131, 52, 48], ⟨356, true, (255913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [106, 122, 37, 133, 23, 68, 41], ⟨367, true, (178727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [107, 123, 38, 134, 82, 30, 73], ⟨567, true, (141603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [105, 119, 59, 133, 130, 12, 8], ⟨568, true, (25087/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [22, 38, 129, 133, 24, 21], ⟨16, true, (120063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [105, 113, 21, 85, 105], ⟨57, false, (418331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [106, 114, 22, 86, 50, 15], ⟨378, true, (4753/31250)⟩⟩]
def state23 : List Endpoint := [⟨378, true, (4753/31250)⟩, ⟨57, false, (418331/1000000)⟩, ⟨16, true, (120063/1000000)⟩, ⟨568, true, (25087/62500)⟩, ⟨567, true, (141603/1000000)⟩, ⟨367, true, (178727/1000000)⟩, ⟨356, true, (255913/1000000)⟩, ⟨135, false, (672583/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨378, true, (4753/31250)⟩, ⟨57, false, (418331/1000000)⟩, ⟨16, true, (120063/1000000)⟩, ⟨568, true, (25087/62500)⟩, ⟨567, true, (141603/1000000)⟩, ⟨367, true, (178727/1000000)⟩, ⟨356, true, (255913/1000000)⟩, ⟨135, false, (672583/1000000)⟩, ⟨179, true, (85333/500000)⟩, ⟨15, true, (32959/200000)⟩, ⟨28, true, (80841/500000)⟩, ⟨248, true, (176429/1000000)⟩, ⟨158, true, (14579/40000)⟩, ⟨146, true, (101433/250000)⟩, ⟨456, true, (39953/125000)⟩, ⟨578, false, (107511/500000)⟩, ⟨358, true, (337363/1000000)⟩, ⟨349, true, (91011/250000)⟩, ⟨129, true, (47411/125000)⟩, ⟨125, true, (209871/500000)⟩, ⟨249, true, (222827/500000)⟩, ⟨89, true, (92231/200000)⟩, ⟨78, true, (352461/1000000)⟩, ⟨18, true, (91539/250000)⟩, ⟨48, true, (205687/500000)⟩, ⟨14, true, (23867/50000)⟩, ⟨39, true, (439633/1000000)⟩, ⟨369, true, (222137/1000000)⟩, ⟨168, true, (160433/1000000)⟩, ⟨138, true, (115503/500000)⟩, ⟨257, true, (73669/500000)⟩, ⟨345, true, (327417/1000000)⟩, ⟨167, true, (54933/250000)⟩, ⟨17, true, (14567/50000)⟩, ⟨678, true, (166461/1000000)⟩, ⟨256, true, (111053/1000000)⟩, ⟨137, true, (8107/31250)⟩, ⟨79, true, (54371/250000)⟩, ⟨259, true, (40027/250000)⟩, ⟨38, true, (67057/500000)⟩, ⟨149, true, (180433/1000000)⟩, ⟨359, true, (80631/500000)⟩, ⟨59, true, (112471/1000000)⟩, ⟨457, true, (18639/200000)⟩, ⟨246, true, (97907/500000)⟩, ⟨239, true, (22751/100000)⟩, ⟨234, true, (18361/125000)⟩, ⟨469, true, (346891/1000000)⟩, ⟨123, true, (304239/1000000)⟩, ⟨347, true, (134873/1000000)⟩, ⟨278, false, (232719/500000)⟩, ⟨78, false, (6121/12500)⟩, ⟨57, true, (250181/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨123, false, (139168613541/250000000000)⟩, ⟨234, false, (135258591987/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 31, 33, 34, 35, 36, 37, 39, 40, 42, 44, 45, 50, 51, 53, 55, 56, 57, 60, 61, 62, 65, 69, 72, 76, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 28, 95, 2, 102, 48, 94], ⟨236, true, (1901/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [52, 35, 96, 97, 34, 24], ⟨16, true, (124871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [53, 36, 97, 98, 39, 23], ⟨69, true, (128887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [54, 37, 98, 99, 77, 90, 19], ⟨356, false, (210691/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [55, 38, 99, 100, 5, 83], ⟨567, false, (24177/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [56, 39, 100, 101, 77, 20], ⟨568, false, (576527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, false⟩, [57, 40, 101, 102, 77, 84], ⟨168, false, (203681/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, true⟩, [74, 20, 99, 51, 76, 75], ⟨236, false, (139463/500000)⟩⟩]
def state24 : List Endpoint := [⟨236, false, (139463/500000)⟩, ⟨168, false, (203681/500000)⟩, ⟨568, false, (576527/1000000)⟩, ⟨567, false, (24177/100000)⟩, ⟨356, false, (210691/500000)⟩, ⟨69, true, (128887/1000000)⟩, ⟨16, true, (124871/1000000)⟩, ⟨236, true, (1901/15625)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [75, 21, 100, 52, 75], ⟨246, false, (319689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [76, 22, 101, 53, 76], ⟨126, false, (347/1600)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [77, 23, 102, 54, 29, 95], ⟨156, true, (114847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [78, 24, 103, 55, 49, 94, 91], ⟨569, true, (31567/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [79, 25, 104, 56, 30, 52], ⟨169, true, (41707/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [78, 2, 105, 48, 107, 29, 42], ⟨368, true, (4539/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 1, 105, 106, 107, 34], ⟨246, true, (98201/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [77, 2, 106, 107, 61, 105, 32], ⟨346, true, (247709/1000000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (247709/1000000)⟩, ⟨246, true, (98201/500000)⟩, ⟨368, true, (4539/31250)⟩, ⟨169, true, (41707/200000)⟩, ⟨569, true, (31567/250000)⟩, ⟨156, true, (114847/500000)⟩, ⟨126, false, (347/1600)⟩, ⟨246, false, (319689/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [78, 3, 107, 108, 83, 56], ⟨146, false, (12631/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [78, 60, 104, 66, 16, 2, 52], ⟨267, true, (129627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [79, 61, 105, 67, 63, 38, 56], ⟨279, true, (114219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [80, 62, 106, 68, 46, 66, 7], ⟨679, true, (37511/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [80, 102, 56, 69, 61, 103, 100], ⟨579, true, (25213/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [80, 100, 21, 108, 60, 93], ⟨78, false, (243451/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [81, 101, 22, 109, 48, 64, 43], ⟨79, true, (62323/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [82, 102, 23, 110, 111, 35], ⟨157, true, (178653/1000000)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (178653/1000000)⟩, ⟨79, true, (62323/250000)⟩, ⟨78, false, (243451/500000)⟩, ⟨579, true, (25213/250000)⟩, ⟨679, true, (37511/200000)⟩, ⟨279, true, (114219/500000)⟩, ⟨267, true, (129627/1000000)⟩, ⟨146, false, (12631/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 56, 105, 106, 70, 72, 23], ⟨237, true, (1039/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 57, 106, 107, 118, 10], ⟨247, true, (163897/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 58, 107, 108, 93, 16], ⟨127, false, (557047/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [10, 59, 108, 109, 18, 119], ⟨267, false, (2311/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [11, 60, 109, 110, 94, 46, 119], ⟨279, false, (41477/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [12, 61, 110, 111, 119, 13], ⟨347, true, (35087/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [13, 62, 111, 112, 115, 44], ⟨457, true, (46917/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [14, 63, 112, 113, 71, 78], ⟨479, true, (19413/200000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (19413/200000)⟩, ⟨457, true, (46917/500000)⟩, ⟨347, true, (35087/250000)⟩, ⟨279, false, (41477/100000)⟩, ⟨267, false, (2311/12500)⟩, ⟨127, false, (557047/1000000)⟩, ⟨247, true, (163897/1000000)⟩, ⟨237, true, (1039/6250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨479, true, (19413/200000)⟩, ⟨457, true, (46917/500000)⟩, ⟨347, true, (35087/250000)⟩, ⟨279, false, (41477/100000)⟩, ⟨267, false, (2311/12500)⟩, ⟨127, false, (557047/1000000)⟩, ⟨247, true, (163897/1000000)⟩, ⟨237, true, (1039/6250)⟩, ⟨157, true, (178653/1000000)⟩, ⟨79, true, (62323/250000)⟩, ⟨78, false, (243451/500000)⟩, ⟨579, true, (25213/250000)⟩, ⟨679, true, (37511/200000)⟩, ⟨279, true, (114219/500000)⟩, ⟨267, true, (129627/1000000)⟩, ⟨146, false, (12631/25000)⟩, ⟨346, true, (247709/1000000)⟩, ⟨246, true, (98201/500000)⟩, ⟨368, true, (4539/31250)⟩, ⟨169, true, (41707/200000)⟩, ⟨569, true, (31567/250000)⟩, ⟨246, false, (319689/1000000)⟩, ⟨236, false, (139463/500000)⟩, ⟨168, false, (203681/500000)⟩, ⟨568, false, (576527/1000000)⟩, ⟨567, false, (24177/100000)⟩, ⟨356, false, (210691/500000)⟩, ⟨69, true, (128887/1000000)⟩, ⟨16, true, (124871/1000000)⟩, ⟨236, true, (1901/15625)⟩, ⟨378, true, (4753/31250)⟩, ⟨57, false, (418331/1000000)⟩, ⟨568, true, (25087/62500)⟩, ⟨567, true, (141603/1000000)⟩, ⟨367, true, (178727/1000000)⟩, ⟨356, true, (255913/1000000)⟩, ⟨135, false, (672583/1000000)⟩, ⟨179, true, (85333/500000)⟩, ⟨15, true, (32959/200000)⟩, ⟨28, true, (80841/500000)⟩, ⟨248, true, (176429/1000000)⟩, ⟨146, true, (101433/250000)⟩, ⟨78, true, (352461/1000000)⟩, ⟨48, true, (205687/500000)⟩, ⟨14, true, (23867/50000)⟩, ⟨168, true, (160433/1000000)⟩, ⟨257, true, (73669/500000)⟩, ⟨345, true, (327417/1000000)⟩, ⟨167, true, (54933/250000)⟩, ⟨17, true, (14567/50000)⟩, ⟨278, false, (232719/500000)⟩, ⟨57, true, (250181/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨145, false, (7559037561/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨34, false, (365616430659/500000000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (47536943401/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 54, 56, 57, 60, 62, 63, 64, 65, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [15, 48, 78, 79, 15], ⟨167, false, (7981/25000)⟩⟩, ⟨.polynomial 76, [98, 28, 89], ⟨29, true, (314887/1000000)⟩⟩, ⟨.polynomial 0, [97, 96, 18], ⟨34, true, (433709/1000000)⟩⟩, ⟨.polynomial 105, [96, 54, 4], ⟨45, true, (87403/200000)⟩⟩, ⟨.polynomial 106, [55, 46, 80], ⟨58, true, (347821/500000)⟩⟩, ⟨.polynomial 78, [33, 96, 50], ⟨18, true, (5911/15625)⟩⟩, ⟨.polynomial 107, [16, 98, 97], ⟨678, false, (150451/500000)⟩⟩, ⟨.polynomial 79, [36, 96, 90], ⟨123, true, (19229/62500)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (19229/62500)⟩, ⟨678, false, (150451/500000)⟩, ⟨18, true, (5911/15625)⟩, ⟨58, true, (347821/500000)⟩, ⟨45, true, (87403/200000)⟩, ⟨34, true, (433709/1000000)⟩, ⟨29, true, (314887/1000000)⟩, ⟨167, false, (7981/25000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 108, [25, 97, 49], ⟨124, true, (347567/500000)⟩⟩, ⟨.polynomial 80, [15, 22, 9], ⟨249, true, (2447/5000)⟩⟩, ⟨.polynomial 82, [99, 24, 58], ⟨127, true, (442359/1000000)⟩⟩, ⟨.polynomial 2, [100, 99, 30], ⟨129, true, (78907/200000)⟩⟩, ⟨.polynomial 3, [96, 42, 88], ⟨358, true, (21131/62500)⟩⟩, ⟨.polynomial 84, [14, 91, 46], ⟨456, true, (328437/1000000)⟩⟩, ⟨.polynomial 85, [92, 14, 26], ⟨469, true, (18881/50000)⟩⟩, ⟨.polynomial 86, [23, 91, 90], ⟨158, true, (364653/1000000)⟩⟩]
def state29 : List Endpoint := [⟨158, true, (364653/1000000)⟩, ⟨469, true, (18881/50000)⟩, ⟨456, true, (328437/1000000)⟩, ⟨358, true, (21131/62500)⟩, ⟨129, true, (78907/200000)⟩, ⟨127, true, (442359/1000000)⟩, ⟨249, true, (2447/5000)⟩, ⟨124, true, (347567/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 87, [65, 107, 10, 108, 26], ⟨16, true, (3997/31250)⟩⟩, ⟨.polynomial 7, [9, 57, 107, 8, 79], ⟨234, true, (154023/1000000)⟩⟩, ⟨.polynomial 8, [0, 6, 10, 8, 84], ⟨239, true, (129113/500000)⟩⟩, ⟨.polynomial 12, [11, 6, 109, 104, 76], ⟨235, true, (9909/40000)⟩⟩, ⟨.polynomial 88, [105, 38, 7, 103, 46], ⟨138, true, (253171/1000000)⟩⟩, ⟨.polynomial 89, [103, 99, 7, 100, 36], ⟨457, true, (2983/31250)⟩⟩, ⟨.polynomial 15, [118, 98, 17, 106, 80], ⟨57, true, (250513/1000000)⟩⟩, ⟨.polynomial 90, [19, 100, 61, 103, 79], ⟨59, true, (11569/100000)⟩⟩]
def state30 : List Endpoint := [⟨59, true, (11569/100000)⟩, ⟨57, true, (250513/1000000)⟩, ⟨457, true, (2983/31250)⟩, ⟨138, true, (253171/1000000)⟩, ⟨235, true, (9909/40000)⟩, ⟨239, true, (129113/500000)⟩, ⟨234, true, (154023/1000000)⟩, ⟨16, true, (3997/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [71, 101, 109, 104, 80], ⟨359, true, (4063/25000)⟩⟩, ⟨.polynomial 19, [110, 101, 109, 9, 83], ⟨157, true, (178689/1000000)⟩⟩, ⟨.polynomial 20, [17, 103, 14, 108, 90], ⟨149, true, (5993/31250)⟩⟩, ⟨.polynomial 109, [119, 45, 118, 61, 20], ⟨36, true, (100131/1000000)⟩⟩, ⟨.polynomial 91, [117, 13, 116, 69, 81], ⟨246, true, (103001/500000)⟩⟩, ⟨.polynomial 91, [118, 14, 117, 70, 50], ⟨169, true, (227883/1000000)⟩⟩, ⟨.polynomial 110, [19, 108, 44, 109, 29], ⟨247, true, (166629/1000000)⟩⟩, ⟨.polynomial 111, [115, 43, 65, 42, 56], ⟨379, true, (146699/1000000)⟩⟩]
def state31 : List Endpoint := [⟨379, true, (146699/1000000)⟩, ⟨247, true, (166629/1000000)⟩, ⟨169, true, (227883/1000000)⟩, ⟨246, true, (103001/500000)⟩, ⟨36, true, (100131/1000000)⟩, ⟨149, true, (5993/31250)⟩, ⟨157, true, (178689/1000000)⟩, ⟨359, true, (4063/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 112, [111, 44, 110, 69, 31], ⟨479, true, (20871/200000)⟩⟩, ⟨.polynomial 23, [72, 20, 28, 123, 96], ⟨38, true, (146679/1000000)⟩⟩, ⟨.polynomial 24, [24, 111, 22, 114, 89], ⟨259, true, (178269/1000000)⟩⟩, ⟨.polynomial 26, [119, 78, 111, 32, 22, 128, 105], ⟨378, true, (40381/250000)⟩⟩, ⟨.polynomial 113, [119, 79, 54, 80, 15, 130, 108], ⟨168, true, (89667/500000)⟩⟩, ⟨.polynomial 114, [74, 134, 50, 20, 25, 129, 42], ⟨69, true, (146813/1000000)⟩⟩, ⟨.polynomial 115, [122, 129, 114, 10, 25, 130, 90], ⟨56, true, (22589/125000)⟩⟩, ⟨.polynomial 116, [59, 78, 127, 34, 4, 130, 106], ⟨256, true, (117723/1000000)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (117723/1000000)⟩, ⟨56, true, (22589/125000)⟩, ⟨69, true, (146813/1000000)⟩, ⟨168, true, (89667/500000)⟩, ⟨378, true, (40381/250000)⟩, ⟨259, true, (178269/1000000)⟩, ⟨38, true, (146679/1000000)⟩, ⟨479, true, (20871/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨256, true, (117723/1000000)⟩, ⟨56, true, (22589/125000)⟩, ⟨69, true, (146813/1000000)⟩, ⟨168, true, (89667/500000)⟩, ⟨378, true, (40381/250000)⟩, ⟨259, true, (178269/1000000)⟩, ⟨38, true, (146679/1000000)⟩, ⟨479, true, (20871/200000)⟩, ⟨379, true, (146699/1000000)⟩, ⟨247, true, (166629/1000000)⟩, ⟨169, true, (227883/1000000)⟩, ⟨246, true, (103001/500000)⟩, ⟨36, true, (100131/1000000)⟩, ⟨149, true, (5993/31250)⟩, ⟨157, true, (178689/1000000)⟩, ⟨359, true, (4063/25000)⟩, ⟨59, true, (11569/100000)⟩, ⟨57, true, (250513/1000000)⟩, ⟨457, true, (2983/31250)⟩, ⟨138, true, (253171/1000000)⟩, ⟨235, true, (9909/40000)⟩, ⟨239, true, (129113/500000)⟩, ⟨16, true, (3997/31250)⟩, ⟨158, true, (364653/1000000)⟩, ⟨469, true, (18881/50000)⟩, ⟨358, true, (21131/62500)⟩, ⟨127, true, (442359/1000000)⟩, ⟨249, true, (2447/5000)⟩, ⟨124, true, (347567/500000)⟩, ⟨123, true, (19229/62500)⟩, ⟨18, true, (5911/15625)⟩, ⟨58, true, (347821/500000)⟩, ⟨29, true, (314887/1000000)⟩, ⟨167, false, (7981/25000)⟩, ⟨347, true, (35087/250000)⟩, ⟨279, false, (41477/100000)⟩, ⟨267, false, (2311/12500)⟩, ⟨127, false, (557047/1000000)⟩, ⟨237, true, (1039/6250)⟩, ⟨79, true, (62323/250000)⟩, ⟨78, false, (243451/500000)⟩, ⟨579, true, (25213/250000)⟩, ⟨679, true, (37511/200000)⟩, ⟨279, true, (114219/500000)⟩, ⟨267, true, (129627/1000000)⟩, ⟨569, true, (31567/250000)⟩, ⟨236, false, (139463/500000)⟩, ⟨168, false, (203681/500000)⟩, ⟨568, false, (576527/1000000)⟩, ⟨567, false, (24177/100000)⟩, ⟨356, false, (210691/500000)⟩, ⟨57, false, (418331/1000000)⟩, ⟨568, true, (25087/62500)⟩, ⟨567, true, (141603/1000000)⟩, ⟨367, true, (178727/1000000)⟩, ⟨356, true, (255913/1000000)⟩, ⟨135, false, (672583/1000000)⟩, ⟨248, true, (176429/1000000)⟩, ⟨146, true, (101433/250000)⟩, ⟨78, true, (352461/1000000)⟩, ⟨48, true, (205687/500000)⟩, ⟨14, true, (23867/50000)⟩, ⟨257, true, (73669/500000)⟩, ⟨278, false, (232719/500000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨478, false, (128340609033/500000000000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨134, false, (404209405557/500000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2010783131/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 31, 32, 34, 35, 38, 39, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 54, 60, 62, 63, 64, 65, 66, 71, 72, 73, 74, 75, 76, 80, 81, 82, 83, 84, 86, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 95, [94, 59, 14, 6, 93, 30, 80], ⟨137, true, (141219/500000)⟩⟩, ⟨.polynomial 117, [88, 10, 14, 63, 91, 27, 36], ⟨145, true, (204671/1000000)⟩⟩, ⟨.polynomial 96, [27, 34, 33, 23, 8, 7, 84], ⟨289, true, (192441/500000)⟩⟩, ⟨.polynomial 36, [106, 0, 103, 30, 63, 100, 86], ⟨468, true, (250709/1000000)⟩⟩, ⟨.polynomial 37, [105, 1, 63, 101, 104, 47, 87], ⟨678, true, (47083/250000)⟩⟩, ⟨.polynomial 38, [66, 98, 94, 109, 107, 99, 76], ⟨17, true, (4648/15625)⟩⟩, ⟨.polynomial 41, [64, 99, 94, 100, 95, 61, 77], ⟨167, true, (228289/1000000)⟩⟩, ⟨.polynomial 41, [65, 100, 95, 101, 96, 62, 40], ⟨345, true, (343651/1000000)⟩⟩]
def state33 : List Endpoint := [⟨345, true, (343651/1000000)⟩, ⟨167, true, (228289/1000000)⟩, ⟨17, true, (4648/15625)⟩, ⟨678, true, (47083/250000)⟩, ⟨468, true, (250709/1000000)⟩, ⟨289, true, (192441/500000)⟩, ⟨145, true, (204671/1000000)⟩, ⟨137, true, (141219/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 118, [28, 97, 101, 36, 46, 6, 78], ⟨257, true, (150553/1000000)⟩⟩, ⟨.polynomial 119, [115, 61, 108, 10, 15, 9, 59], ⟨28, true, (169449/1000000)⟩⟩, ⟨.polynomial 120, [105, 108, 67, 102, 109, 68, 57], ⟨234, true, (77069/500000)⟩⟩, ⟨.polynomial 46, [0, 21, 107, 108, 40, 35, 88], ⟨369, true, (30421/125000)⟩⟩, ⟨.polynomial 99, [35, 0, 31, 57, 37, 22, 68], ⟨689, true, (73507/250000)⟩⟩, ⟨.polynomial 50, [25, 114, 67], ⟨37, true, (185929/500000)⟩⟩, ⟨.polynomial 51, [26, 16, 2], ⟨39, true, (61289/125000)⟩⟩, ⟨.polynomial 53, [117, 9, 104], ⟨14, true, (30217/62500)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (30217/62500)⟩, ⟨39, true, (61289/125000)⟩, ⟨37, true, (185929/500000)⟩, ⟨689, true, (73507/250000)⟩, ⟨369, true, (30421/125000)⟩, ⟨234, true, (77069/500000)⟩, ⟨28, true, (169449/1000000)⟩, ⟨257, true, (150553/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [119, 116, 12], ⟨48, true, (436709/1000000)⟩⟩, ⟨.polynomial 56, [34, 76, 103], ⟨58, true, (347987/500000)⟩⟩, ⟨.polynomial 57, [40, 118, 21], ⟨18, true, (200119/500000)⟩⟩, ⟨.polynomial 58, [120, 119, 14], ⟨78, true, (93583/250000)⟩⟩, ⟨.polynomial 59, [120, 22, 7], ⟨89, true, (533841/1000000)⟩⟩, ⟨.polynomial 121, [32, 119, 79], ⟨124, true, (352367/500000)⟩⟩, ⟨.polynomial 122, [31, 85, 88], ⟨248, false, (555491/1000000)⟩⟩, ⟨.polynomial 61, [32, 66, 30], ⟨249, true, (249711/500000)⟩⟩]
def state35 : List Endpoint := [⟨249, true, (249711/500000)⟩, ⟨248, false, (555491/1000000)⟩, ⟨124, true, (352367/500000)⟩, ⟨89, true, (533841/1000000)⟩, ⟨78, true, (93583/250000)⟩, ⟨18, true, (200119/500000)⟩, ⟨58, true, (347987/500000)⟩, ⟨48, true, (436709/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨249, true, (249711/500000)⟩, ⟨248, false, (555491/1000000)⟩, ⟨124, true, (352367/500000)⟩, ⟨89, true, (533841/1000000)⟩, ⟨78, true, (93583/250000)⟩, ⟨18, true, (200119/500000)⟩, ⟨58, true, (347987/500000)⟩, ⟨48, true, (436709/1000000)⟩, ⟨14, true, (30217/62500)⟩, ⟨39, true, (61289/125000)⟩, ⟨37, true, (185929/500000)⟩, ⟨369, true, (30421/125000)⟩, ⟨234, true, (77069/500000)⟩, ⟨28, true, (169449/1000000)⟩, ⟨257, true, (150553/1000000)⟩, ⟨345, true, (343651/1000000)⟩, ⟨167, true, (228289/1000000)⟩, ⟨17, true, (4648/15625)⟩, ⟨678, true, (47083/250000)⟩, ⟨145, true, (204671/1000000)⟩, ⟨137, true, (141219/500000)⟩, ⟨256, true, (117723/1000000)⟩, ⟨69, true, (146813/1000000)⟩, ⟨168, true, (89667/500000)⟩, ⟨378, true, (40381/250000)⟩, ⟨259, true, (178269/1000000)⟩, ⟨38, true, (146679/1000000)⟩, ⟨479, true, (20871/200000)⟩, ⟨379, true, (146699/1000000)⟩, ⟨247, true, (166629/1000000)⟩, ⟨169, true, (227883/1000000)⟩, ⟨246, true, (103001/500000)⟩, ⟨36, true, (100131/1000000)⟩, ⟨149, true, (5993/31250)⟩, ⟨157, true, (178689/1000000)⟩, ⟨359, true, (4063/25000)⟩, ⟨59, true, (11569/100000)⟩, ⟨57, true, (250513/1000000)⟩, ⟨457, true, (2983/31250)⟩, ⟨235, true, (9909/40000)⟩, ⟨239, true, (129113/500000)⟩, ⟨16, true, (3997/31250)⟩, ⟨123, true, (19229/62500)⟩, ⟨347, true, (35087/250000)⟩, ⟨267, false, (2311/12500)⟩, ⟨127, false, (557047/1000000)⟩, ⟨237, true, (1039/6250)⟩, ⟨79, true, (62323/250000)⟩, ⟨78, false, (243451/500000)⟩, ⟨579, true, (25213/250000)⟩, ⟨679, true, (37511/200000)⟩, ⟨267, true, (129627/1000000)⟩, ⟨236, false, (139463/500000)⟩, ⟨568, false, (576527/1000000)⟩, ⟨567, false, (24177/100000)⟩, ⟨356, false, (210691/500000)⟩, ⟨57, false, (418331/1000000)⟩, ⟨567, true, (141603/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 53, 58, 60, 61, 62, 63, 64, 65, 66, 68, 70, 72, 73, 74, 75, 77, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 123, [88, 51, 16], ⟨127, true, (112729/250000)⟩⟩, ⟨.polynomial 62, [89, 88, 31], ⟨129, true, (413883/1000000)⟩⟩, ⟨.polynomial 124, [45, 22, 83], ⟨134, true, (257893/500000)⟩⟩, ⟨.polynomial 64, [46, 31, 30], ⟨349, true, (195701/500000)⟩⟩, ⟨.polynomial 65, [89, 28, 82], ⟨358, true, (86881/250000)⟩⟩, ⟨.polynomial 65, [90, 67, 29], ⟨578, false, (204861/1000000)⟩⟩, ⟨.polynomial 102, [44, 86, 63], ⟨456, true, (330059/1000000)⟩⟩, ⟨.polynomial 66, [88, 87, 23], ⟨146, true, (414289/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (414289/1000000)⟩, ⟨456, true, (330059/1000000)⟩, ⟨578, false, (204861/1000000)⟩, ⟨358, true, (86881/250000)⟩, ⟨349, true, (195701/500000)⟩, ⟨134, true, (257893/500000)⟩, ⟨129, true, (413883/1000000)⟩, ⟨127, true, (112729/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [88, 35, 58], ⟨469, true, (38491/100000)⟩⟩, ⟨.polynomial 68, [43, 87, 86], ⟨158, true, (364689/1000000)⟩⟩, ⟨.polynomial 69, [17, 86], ⟨248, true, (37459/200000)⟩⟩, ⟨.polynomial 103, [28, 67], ⟨15, true, (43957/250000)⟩⟩, ⟨.polynomial 125, [7, 65], ⟨368, true, (151671/1000000)⟩⟩, ⟨.polynomial 126, [68, 65], ⟨235, false, (579343/1000000)⟩⟩, ⟨.polynomial 104, [12, 59], ⟨179, true, (94257/500000)⟩⟩, ⟨.polynomial 127, [69, 59], ⟨257, false, (147551/500000)⟩⟩]
def state37 : List Endpoint := [⟨257, false, (147551/500000)⟩, ⟨179, true, (94257/500000)⟩, ⟨235, false, (579343/1000000)⟩, ⟨368, true, (151671/1000000)⟩, ⟨15, true, (43957/250000)⟩, ⟨248, true, (37459/200000)⟩, ⟨158, true, (364689/1000000)⟩, ⟨469, true, (38491/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 128, [35], ⟨134, false, (795329/1000000)⟩⟩, ⟨.polynomial 73, [32], ⟨135, false, (656349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 105, 40, 113, 112, 57, 53], ⟨356, true, (262711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [94, 106, 41, 114, 29, 65, 47], ⟨367, true, (196621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [95, 107, 42, 115, 57, 34, 69], ⟨567, true, (18167/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [93, 99, 25, 58, 93], ⟨57, false, (19823/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [94, 100, 26, 59, 48, 17], ⟨378, true, (83197/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [94, 46, 113, 64, 119, 65, 112], ⟨236, true, (122129/1000000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (122129/1000000)⟩, ⟨378, true, (83197/500000)⟩, ⟨57, false, (19823/50000)⟩, ⟨567, true, (18167/125000)⟩, ⟨367, true, (196621/1000000)⟩, ⟨356, true, (262711/1000000)⟩, ⟨135, false, (656349/1000000)⟩, ⟨134, false, (795329/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [72, 42, 114, 115, 61, 30], ⟨56, true, (90391/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [73, 43, 115, 116, 42, 30], ⟨16, true, (26653/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [74, 44, 116, 117, 73, 29], ⟨69, true, (149581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [75, 45, 117, 118, 101, 112, 22], ⟨356, false, (417217/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [76, 46, 118, 119, 6, 106], ⟨567, false, (227247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [77, 47, 119, 120, 101, 23], ⟨568, false, (572947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [99, 22, 118, 61, 99], ⟨246, false, (77783/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [100, 23, 119, 62, 100], ⟨126, false, (19813/100000)⟩⟩]
def state39 : List Endpoint := [⟨126, false, (19813/100000)⟩, ⟨246, false, (77783/250000)⟩, ⟨568, false, (572947/1000000)⟩, ⟨567, false, (227247/1000000)⟩, ⟨356, false, (417217/1000000)⟩, ⟨69, true, (149581/1000000)⟩, ⟨16, true, (26653/200000)⟩, ⟨56, true, (90391/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, true⟩, [101, 24, 120, 63, 33, 97], ⟨268, false, (178331/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [102, 25, 121, 64, 58, 115, 112], ⟨569, true, (136163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [103, 26, 122, 65, 32, 67], ⟨169, true, (231301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [104, 116, 34, 64, 60, 117, 114], ⟨579, true, (102689/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [100, 1, 123, 124, 38, 36], ⟨246, true, (103759/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [101, 2, 124, 125, 49, 34, 33], ⟨346, true, (257351/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [102, 3, 125, 126, 107, 71], ⟨146, false, (100657/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [102, 77, 124, 82, 15, 2, 60], ⟨267, true, (5439/40000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (5439/40000)⟩, ⟨146, false, (100657/200000)⟩, ⟨346, true, (257351/1000000)⟩, ⟨246, true, (103759/500000)⟩, ⟨579, true, (102689/1000000)⟩, ⟨169, true, (231301/1000000)⟩, ⟨569, true, (136163/1000000)⟩, ⟨268, false, (178331/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨267, true, (5439/40000)⟩, ⟨146, false, (100657/200000)⟩, ⟨346, true, (257351/1000000)⟩, ⟨246, true, (103759/500000)⟩, ⟨579, true, (102689/1000000)⟩, ⟨169, true, (231301/1000000)⟩, ⟨569, true, (136163/1000000)⟩, ⟨268, false, (178331/500000)⟩, ⟨126, false, (19813/100000)⟩, ⟨246, false, (77783/250000)⟩, ⟨568, false, (572947/1000000)⟩, ⟨567, false, (227247/1000000)⟩, ⟨356, false, (417217/1000000)⟩, ⟨69, true, (149581/1000000)⟩, ⟨16, true, (26653/200000)⟩, ⟨56, true, (90391/500000)⟩, ⟨236, true, (122129/1000000)⟩, ⟨378, true, (83197/500000)⟩, ⟨57, false, (19823/50000)⟩, ⟨567, true, (18167/125000)⟩, ⟨367, true, (196621/1000000)⟩, ⟨356, true, (262711/1000000)⟩, ⟨135, false, (656349/1000000)⟩, ⟨134, false, (795329/1000000)⟩, ⟨257, false, (147551/500000)⟩, ⟨179, true, (94257/500000)⟩, ⟨235, false, (579343/1000000)⟩, ⟨368, true, (151671/1000000)⟩, ⟨15, true, (43957/250000)⟩, ⟨248, true, (37459/200000)⟩, ⟨158, true, (364689/1000000)⟩, ⟨469, true, (38491/100000)⟩, ⟨146, true, (414289/1000000)⟩, ⟨456, true, (330059/1000000)⟩, ⟨134, true, (257893/500000)⟩, ⟨129, true, (413883/1000000)⟩, ⟨249, true, (249711/500000)⟩, ⟨124, true, (352367/500000)⟩, ⟨89, true, (533841/1000000)⟩, ⟨78, true, (93583/250000)⟩, ⟨58, true, (347987/500000)⟩, ⟨48, true, (436709/1000000)⟩, ⟨14, true, (30217/62500)⟩, ⟨39, true, (61289/125000)⟩, ⟨369, true, (30421/125000)⟩, ⟨234, true, (77069/500000)⟩, ⟨28, true, (169449/1000000)⟩, ⟨167, true, (228289/1000000)⟩, ⟨17, true, (4648/15625)⟩, ⟨678, true, (47083/250000)⟩, ⟨145, true, (204671/1000000)⟩, ⟨137, true, (141219/500000)⟩, ⟨256, true, (117723/1000000)⟩, ⟨168, true, (89667/500000)⟩, ⟨259, true, (178269/1000000)⟩, ⟨38, true, (146679/1000000)⟩, ⟨36, true, (100131/1000000)⟩, ⟨149, true, (5993/31250)⟩, ⟨359, true, (4063/25000)⟩, ⟨59, true, (11569/100000)⟩, ⟨457, true, (2983/31250)⟩, ⟨239, true, (129113/500000)⟩, ⟨123, true, (19229/62500)⟩, ⟨347, true, (35087/250000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (270900264921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 56, 57, 58, 59, 60, 61, 63, 65, 66, 72, 73, 75, 76, 78, 80, 82, 83, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [69, 60, 91, 63, 61, 36, 54], ⟨279, true, (256301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [70, 61, 92, 64, 45, 32, 7], ⟨679, true, (41119/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [70, 86, 19, 93, 102, 42], ⟨57, true, (12529/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [71, 87, 20, 94, 58, 81], ⟨78, false, (242179/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [72, 88, 21, 95, 47, 63, 42], ⟨79, true, (138091/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [73, 89, 22, 96, 97, 35], ⟨157, true, (22337/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 53, 92, 93, 51, 68, 22], ⟨237, true, (42733/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 54, 93, 94, 44, 10], ⟨247, true, (168571/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (168571/1000000)⟩, ⟨237, true, (42733/250000)⟩, ⟨157, true, (22337/125000)⟩, ⟨79, true, (138091/500000)⟩, ⟨78, false, (242179/500000)⟩, ⟨57, true, (12529/50000)⟩, ⟨679, true, (41119/200000)⟩, ⟨279, true, (256301/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 55, 94, 95, 83, 16], ⟨127, false, (69071/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [10, 56, 95, 96, 18, 103], ⟨267, false, (89481/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [11, 57, 96, 97, 84, 45, 103], ⟨279, false, (50863/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [12, 58, 97, 98, 45, 13], ⟨347, true, (8929/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [13, 59, 98, 99, 35, 102], ⟨137, false, (484213/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [14, 60, 99, 100, 63, 46], ⟨457, true, (9881/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [15, 61, 100, 101, 71, 45], ⟨479, true, (106563/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [16, 62, 101, 102, 16], ⟨167, false, (63457/200000)⟩⟩]
def state42 : List Endpoint := [⟨167, false, (63457/200000)⟩, ⟨479, true, (106563/1000000)⟩, ⟨457, true, (9881/100000)⟩, ⟨137, false, (484213/1000000)⟩, ⟨347, true, (8929/62500)⟩, ⟨279, false, (50863/125000)⟩, ⟨267, false, (89481/500000)⟩, ⟨127, false, (69071/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 75, [117, 113, 16], ⟨27, true, (12879/40000)⟩⟩, ⟨.polynomial 76, [118, 30, 110], ⟨29, true, (335581/1000000)⟩⟩, ⟨.polynomial 0, [74, 117, 20], ⟨34, true, (225241/500000)⟩⟩, ⟨.polynomial 129, [75, 34, 40], ⟨35, true, (67953/125000)⟩⟩, ⟨.polynomial 130, [76, 117, 40], ⟨37, true, (48719/125000)⟩⟩, ⟨.polynomial 106, [18, 60, 105], ⟨58, true, (89739/125000)⟩⟩, ⟨.polynomial 78, [36, 118, 75], ⟨18, true, (405599/1000000)⟩⟩, ⟨.polynomial 107, [19, 120, 119], ⟨678, false, (149179/500000)⟩⟩]
def state43 : List Endpoint := [⟨678, false, (149179/500000)⟩, ⟨18, true, (405599/1000000)⟩, ⟨58, true, (89739/125000)⟩, ⟨37, true, (48719/125000)⟩, ⟨35, true, (67953/125000)⟩, ⟨34, true, (225241/500000)⟩, ⟨29, true, (335581/1000000)⟩, ⟨27, true, (12879/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [40, 118, 114], ⟨123, true, (308129/1000000)⟩⟩, ⟨.polynomial 108, [28, 119, 57], ⟨124, true, (714807/1000000)⟩⟩, ⟨.polynomial 80, [18, 25, 11], ⟨249, true, (106287/200000)⟩⟩, ⟨.polynomial 82, [121, 27, 74], ⟨127, true, (28579/62500)⟩⟩, ⟨.polynomial 2, [122, 121, 33], ⟨129, true, (417301/1000000)⟩⟩, ⟨.polynomial 131, [17, 80, 116], ⟨134, true, (259151/500000)⟩⟩, ⟨.polynomial 3, [121, 47, 114], ⟨358, true, (176197/500000)⟩⟩, ⟨.polynomial 84, [17, 117, 50], ⟨456, true, (168573/500000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (168573/500000)⟩, ⟨358, true, (176197/500000)⟩, ⟨134, true, (259151/500000)⟩, ⟨129, true, (417301/1000000)⟩, ⟨127, true, (28579/62500)⟩, ⟨249, true, (106287/200000)⟩, ⟨124, true, (714807/1000000)⟩, ⟨123, true, (308129/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (168573/500000)⟩, ⟨358, true, (176197/500000)⟩, ⟨134, true, (259151/500000)⟩, ⟨129, true, (417301/1000000)⟩, ⟨127, true, (28579/62500)⟩, ⟨249, true, (106287/200000)⟩, ⟨124, true, (714807/1000000)⟩, ⟨123, true, (308129/1000000)⟩, ⟨678, false, (149179/500000)⟩, ⟨18, true, (405599/1000000)⟩, ⟨58, true, (89739/125000)⟩, ⟨37, true, (48719/125000)⟩, ⟨35, true, (67953/125000)⟩, ⟨34, true, (225241/500000)⟩, ⟨29, true, (335581/1000000)⟩, ⟨27, true, (12879/40000)⟩, ⟨167, false, (63457/200000)⟩, ⟨479, true, (106563/1000000)⟩, ⟨137, false, (484213/1000000)⟩, ⟨279, false, (50863/125000)⟩, ⟨267, false, (89481/500000)⟩, ⟨127, false, (69071/125000)⟩, ⟨237, true, (42733/250000)⟩, ⟨157, true, (22337/125000)⟩, ⟨79, true, (138091/500000)⟩, ⟨78, false, (242179/500000)⟩, ⟨679, true, (41119/200000)⟩, ⟨279, true, (256301/1000000)⟩, ⟨267, true, (5439/40000)⟩, ⟨146, false, (100657/200000)⟩, ⟨346, true, (257351/1000000)⟩, ⟨579, true, (102689/1000000)⟩, ⟨569, true, (136163/1000000)⟩, ⟨268, false, (178331/500000)⟩, ⟨246, false, (77783/250000)⟩, ⟨568, false, (572947/1000000)⟩, ⟨567, false, (227247/1000000)⟩, ⟨356, false, (417217/1000000)⟩, ⟨236, true, (122129/1000000)⟩, ⟨57, false, (19823/50000)⟩, ⟨567, true, (18167/125000)⟩, ⟨367, true, (196621/1000000)⟩, ⟨356, true, (262711/1000000)⟩, ⟨135, false, (656349/1000000)⟩, ⟨134, false, (795329/1000000)⟩, ⟨257, false, (147551/500000)⟩, ⟨179, true, (94257/500000)⟩, ⟨235, false, (579343/1000000)⟩, ⟨368, true, (151671/1000000)⟩, ⟨15, true, (43957/250000)⟩, ⟨248, true, (37459/200000)⟩, ⟨146, true, (414289/1000000)⟩, ⟨78, true, (93583/250000)⟩, ⟨48, true, (436709/1000000)⟩, ⟨14, true, (30217/62500)⟩, ⟨369, true, (30421/125000)⟩, ⟨28, true, (169449/1000000)⟩, ⟨17, true, (4648/15625)⟩, ⟨678, true, (47083/250000)⟩, ⟨145, true, (204671/1000000)⟩, ⟨256, true, (117723/1000000)⟩, ⟨359, true, (4063/25000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨258, false, (1589332659/1953125000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 39, 41, 42, 43, 44, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 71, 73, 74, 76, 78, 80, 81, 82, 84, 90, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 134] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 85, [84, 17, 26], ⟨469, true, (202579/500000)⟩⟩, ⟨.polynomial 86, [24, 83, 82], ⟨158, true, (45587/125000)⟩⟩, ⟨.polynomial 132, [42, 84, 60], ⟨568, true, (106667/250000)⟩⟩, ⟨.polynomial 133, [18, 97, 59, 98, 28], ⟨26, true, (23589/250000)⟩⟩, ⟨.polynomial 87, [61, 98, 13, 99, 29], ⟨16, true, (67497/500000)⟩⟩, ⟨.polynomial 7, [12, 55, 98, 11, 74], ⟨234, true, (32167/200000)⟩⟩, ⟨.polynomial 8, [0, 9, 13, 11, 79], ⟨239, true, (35261/125000)⟩⟩, ⟨.polynomial 12, [14, 8, 100, 97, 72], ⟨235, true, (15947/62500)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (15947/62500)⟩, ⟨239, true, (35261/125000)⟩, ⟨234, true, (32167/200000)⟩, ⟨16, true, (67497/500000)⟩, ⟨26, true, (23589/250000)⟩, ⟨568, true, (106667/250000)⟩, ⟨158, true, (45587/125000)⟩, ⟨469, true, (202579/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 12, [15, 9, 101, 98, 55], ⟨138, true, (270577/1000000)⟩⟩, ⟨.polynomial 134, [11, 93, 39, 94, 38], ⟨347, true, (143329/1000000)⟩⟩, ⟨.polynomial 89, [69, 94, 10, 95, 39], ⟨457, true, (2503/25000)⟩⟩, ⟨.polynomial 135, [23, 94, 60, 72, 54], ⟨59, true, (30141/250000)⟩⟩, ⟨.polynomial 16, [22, 98, 0, 99, 89], ⟨589, true, (57233/500000)⟩⟩, ⟨.polynomial 19, [103, 95, 102, 11, 79], ⟨157, true, (178697/1000000)⟩⟩, ⟨.polynomial 136, [56, 45, 103, 46, 50], ⟨359, true, (87219/500000)⟩⟩, ⟨.polynomial 20, [21, 98, 18, 74, 86], ⟨149, true, (104277/500000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (104277/500000)⟩, ⟨359, true, (87219/500000)⟩, ⟨157, true, (178697/1000000)⟩, ⟨589, true, (57233/500000)⟩, ⟨59, true, (30141/250000)⟩, ⟨457, true, (2503/25000)⟩, ⟨347, true, (143329/1000000)⟩, ⟨138, true, (270577/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 109, [111, 64, 110, 57, 24], ⟨36, true, (27141/250000)⟩⟩, ⟨.polynomial 137, [77, 68, 109, 17, 51], ⟨156, true, (25753/100000)⟩⟩, ⟨.polynomial 91, [110, 17, 109, 69, 81], ⟨246, true, (107747/500000)⟩⟩, ⟨.polynomial 91, [111, 18, 110, 70, 53], ⟨169, true, (244939/1000000)⟩⟩, ⟨.polynomial 91, [54, 83, 111, 71, 19], ⟨126, false, (88239/500000)⟩⟩, ⟨.polynomial 138, [32, 103, 73, 110, 83], ⟨57, true, (10397/40000)⟩⟩, ⟨.polynomial 138, [33, 104, 74, 111, 61], ⟨378, true, (35847/200000)⟩⟩, ⟨.polynomial 139, [45, 9, 27, 112, 41], ⟨257, true, (30181/200000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (30181/200000)⟩, ⟨378, true, (35847/200000)⟩, ⟨57, true, (10397/40000)⟩, ⟨126, false, (88239/500000)⟩, ⟨169, true, (244939/1000000)⟩, ⟨246, true, (107747/500000)⟩, ⟨156, true, (25753/100000)⟩, ⟨36, true, (27141/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 110, [28, 108, 52, 109, 40], ⟨247, true, (34777/200000)⟩⟩, ⟨.polynomial 140, [1, 71, 29, 56, 44], ⟨157, true, (18531/100000)⟩⟩, ⟨.polynomial 111, [115, 52, 67, 57, 62], ⟨379, true, (43247/250000)⟩⟩, ⟨.polynomial 112, [112, 53, 111, 73, 43], ⟨479, true, (57759/500000)⟩⟩, ⟨.polynomial 23, [84, 29, 38, 121, 98], ⟨38, true, (155429/1000000)⟩⟩, ⟨.polynomial 24, [34, 112, 32, 115, 93], ⟨259, true, (95669/500000)⟩⟩, ⟨.polynomial 114, [76, 26, 57, 25, 33, 125, 51], ⟨69, true, (165039/1000000)⟩⟩, ⟨.polynomial 115, [120, 125, 113, 14, 32, 126, 93], ⟨56, true, (37689/200000)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (37689/200000)⟩, ⟨69, true, (165039/1000000)⟩, ⟨259, true, (95669/500000)⟩, ⟨38, true, (155429/1000000)⟩, ⟨479, true, (57759/500000)⟩, ⟨379, true, (43247/250000)⟩, ⟨157, true, (18531/100000)⟩, ⟨247, true, (34777/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 116, [64, 88, 123, 42, 2, 126, 106], ⟨256, true, (24921/200000)⟩⟩, ⟨.polynomial 95, [123, 85, 7, 4, 122, 42, 109], ⟨137, true, (150747/500000)⟩⟩, ⟨.polynomial 141, [0, 125, 80, 72, 7, 126, 54], ⟨139, true, (187609/500000)⟩⟩, ⟨.polynomial 117, [118, 10, 19, 11, 121, 39, 54], ⟨145, true, (55399/250000)⟩⟩, ⟨.polynomial 34, [49, 127, 133, 29, 19, 41, 115], ⟨346, true, (26383/100000)⟩⟩, ⟨.polynomial 96, [38, 51, 47, 30, 8, 7, 115], ⟨289, true, (108013/250000)⟩⟩, ⟨.polynomial 36, [135, 0, 132, 43, 91, 129, 117], ⟨468, true, (54609/200000)⟩⟩, ⟨.polynomial 37, [134, 1, 91, 130, 133, 66, 118], ⟨678, true, (51807/250000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (51807/250000)⟩, ⟨468, true, (54609/200000)⟩, ⟨289, true, (108013/250000)⟩, ⟨346, true, (26383/100000)⟩, ⟨145, true, (55399/250000)⟩, ⟨139, true, (187609/500000)⟩, ⟨137, true, (150747/500000)⟩, ⟨256, true, (24921/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨678, true, (51807/250000)⟩, ⟨468, true, (54609/200000)⟩, ⟨346, true, (26383/100000)⟩, ⟨145, true, (55399/250000)⟩, ⟨139, true, (187609/500000)⟩, ⟨256, true, (24921/200000)⟩, ⟨56, true, (37689/200000)⟩, ⟨69, true, (165039/1000000)⟩, ⟨259, true, (95669/500000)⟩, ⟨38, true, (155429/1000000)⟩, ⟨479, true, (57759/500000)⟩, ⟨379, true, (43247/250000)⟩, ⟨157, true, (18531/100000)⟩, ⟨247, true, (34777/200000)⟩, ⟨378, true, (35847/200000)⟩, ⟨57, true, (10397/40000)⟩, ⟨126, false, (88239/500000)⟩, ⟨169, true, (244939/1000000)⟩, ⟨246, true, (107747/500000)⟩, ⟨156, true, (25753/100000)⟩, ⟨36, true, (27141/250000)⟩, ⟨149, true, (104277/500000)⟩, ⟨359, true, (87219/500000)⟩, ⟨589, true, (57233/500000)⟩, ⟨59, true, (30141/250000)⟩, ⟨457, true, (2503/25000)⟩, ⟨347, true, (143329/1000000)⟩, ⟨138, true, (270577/1000000)⟩, ⟨235, true, (15947/62500)⟩, ⟨239, true, (35261/125000)⟩, ⟨234, true, (32167/200000)⟩, ⟨16, true, (67497/500000)⟩, ⟨26, true, (23589/250000)⟩, ⟨568, true, (106667/250000)⟩, ⟨158, true, (45587/125000)⟩, ⟨469, true, (202579/500000)⟩, ⟨358, true, (176197/500000)⟩, ⟨134, true, (259151/500000)⟩, ⟨129, true, (417301/1000000)⟩, ⟨127, true, (28579/62500)⟩, ⟨124, true, (714807/1000000)⟩, ⟨123, true, (308129/1000000)⟩, ⟨58, true, (89739/125000)⟩, ⟨35, true, (67953/125000)⟩, ⟨167, false, (63457/200000)⟩, ⟨267, false, (89481/500000)⟩, ⟨237, true, (42733/250000)⟩, ⟨79, true, (138091/500000)⟩, ⟨78, false, (242179/500000)⟩, ⟨679, true, (41119/200000)⟩, ⟨279, true, (256301/1000000)⟩, ⟨267, true, (5439/40000)⟩, ⟨579, true, (102689/1000000)⟩, ⟨569, true, (136163/1000000)⟩, ⟨268, false, (178331/500000)⟩, ⟨568, false, (572947/1000000)⟩, ⟨567, false, (227247/1000000)⟩, ⟨356, false, (417217/1000000)⟩, ⟨57, false, (19823/50000)⟩, ⟨567, true, (18167/125000)⟩, ⟨367, true, (196621/1000000)⟩, ⟨356, true, (262711/1000000)⟩, ⟨135, false, (656349/1000000)⟩, ⟨134, false, (795329/1000000)⟩, ⟨257, false, (147551/500000)⟩, ⟨368, true, (151671/1000000)⟩, ⟨146, true, (414289/1000000)⟩, ⟨78, true, (93583/250000)⟩, ⟨14, true, (30217/62500)⟩, ⟨369, true, (30421/125000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 50, 52, 56, 60, 62, 64, 65, 66, 67, 68, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 88, 91, 92, 94, 95, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [68, 96, 92, 43, 103, 97, 75], ⟨17, true, (74753/250000)⟩⟩, ⟨.polynomial 41, [67, 97, 92, 98, 93, 62, 76], ⟨167, true, (11563/50000)⟩⟩, ⟨.polynomial 41, [68, 98, 93, 99, 94, 63, 46], ⟨345, true, (350269/1000000)⟩⟩, ⟨.polynomial 142, [36, 7, 26, 98, 56, 30, 65], ⟨689, true, (158133/500000)⟩⟩, ⟨.polynomial 118, [32, 96, 100, 44, 50, 7, 67], ⟨257, true, (32209/200000)⟩⟩, ⟨.polynomial 119, [110, 38, 105, 11, 14, 10, 62], ⟨28, true, (45883/250000)⟩⟩, ⟨.polynomial 143, [47, 39, 33, 11, 106, 25, 63], ⟨128, true, (453323/1000000)⟩⟩, ⟨.polynomial 144, [112, 96, 107, 22, 1, 103, 71], ⟨38, true, (169061/1000000)⟩⟩]
def state50 : List Endpoint := [⟨38, true, (169061/1000000)⟩, ⟨128, true, (453323/1000000)⟩, ⟨28, true, (45883/250000)⟩, ⟨257, true, (32209/200000)⟩, ⟨689, true, (158133/500000)⟩, ⟨345, true, (350269/1000000)⟩, ⟨167, true, (11563/50000)⟩, ⟨17, true, (74753/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 98, [49, 97, 1, 104, 108, 20, 72], ⟨138, true, (298367/1000000)⟩⟩, ⟨.polynomial 145, [49, 61, 30, 4, 47, 34, 88], ⟨157, true, (46841/250000)⟩⟩, ⟨.polynomial 146, [75, 62, 6, 106, 79, 99, 66], ⟨389, true, (59513/200000)⟩⟩, ⟨.polynomial 44, [47, 42, 53, 106, 3, 30, 96], ⟨168, true, (97301/500000)⟩⟩, ⟨.polynomial 46, [42, 29, 49, 110, 53, 47, 92], ⟨369, true, (25957/100000)⟩⟩, ⟨.polynomial 99, [47, 0, 4, 66, 49, 30, 75], ⟨689, true, (337633/1000000)⟩⟩, ⟨.polynomial 147, [46, 116, 65], ⟨27, true, (323331/1000000)⟩⟩, ⟨.polynomial 49, [35, 119, 17], ⟨34, true, (232697/500000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (232697/500000)⟩, ⟨27, true, (323331/1000000)⟩, ⟨689, true, (337633/1000000)⟩, ⟨369, true, (25957/100000)⟩, ⟨168, true, (97301/500000)⟩, ⟨389, true, (59513/200000)⟩, ⟨157, true, (46841/250000)⟩, ⟨138, true, (298367/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 148, [36, 22, 77], ⟨35, true, (13993/25000)⟩⟩, ⟨.polynomial 50, [37, 119, 77], ⟨37, true, (79637/200000)⟩⟩, ⟨.polynomial 51, [38, 25, 5], ⟨39, true, (533173/1000000)⟩⟩, ⟨.polynomial 53, [122, 18, 111], ⟨14, true, (121253/250000)⟩⟩, ⟨.polynomial 54, [124, 121, 21], ⟨48, true, (91809/200000)⟩⟩, ⟨.polynomial 56, [36, 88, 110], ⟨58, true, (727257/1000000)⟩⟩, ⟨.polynomial 57, [53, 123, 10], ⟨18, true, (105649/250000)⟩⟩, ⟨.polynomial 58, [125, 124, 23], ⟨78, true, (98307/250000)⟩⟩]
def state52 : List Endpoint := [⟨78, true, (98307/250000)⟩, ⟨18, true, (105649/250000)⟩, ⟨58, true, (727257/1000000)⟩, ⟨48, true, (91809/200000)⟩, ⟨14, true, (121253/250000)⟩, ⟨39, true, (533173/1000000)⟩, ⟨37, true, (79637/200000)⟩, ⟨35, true, (13993/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 59, [125, 31, 10], ⟨89, true, (74459/125000)⟩⟩, ⟨.polynomial 60, [38, 64, 117], ⟨124, true, (724149/1000000)⟩⟩, ⟨.polynomial 60, [106, 39, 118], ⟨127, false, (34471/62500)⟩⟩, ⟨.polynomial 61, [40, 77, 37], ⟨249, true, (68213/125000)⟩⟩, ⟨.polynomial 149, [33, 82, 83], ⟨258, false, (201251/250000)⟩⟩, ⟨.polynomial 123, [128, 80, 27], ⟨127, true, (92047/200000)⟩⟩, ⟨.polynomial 62, [129, 128, 47], ⟨129, true, (430939/1000000)⟩⟩, ⟨.polynomial 64, [57, 42, 41], ⟨349, true, (86367/200000)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (86367/200000)⟩, ⟨129, true, (430939/1000000)⟩, ⟨127, true, (92047/200000)⟩, ⟨258, false, (201251/250000)⟩, ⟨249, true, (68213/125000)⟩, ⟨127, false, (34471/62500)⟩, ⟨124, true, (724149/1000000)⟩, ⟨89, true, (74459/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨349, true, (86367/200000)⟩, ⟨129, true, (430939/1000000)⟩, ⟨127, true, (92047/200000)⟩, ⟨258, false, (201251/250000)⟩, ⟨249, true, (68213/125000)⟩, ⟨127, false, (34471/62500)⟩, ⟨124, true, (724149/1000000)⟩, ⟨89, true, (74459/125000)⟩, ⟨78, true, (98307/250000)⟩, ⟨18, true, (105649/250000)⟩, ⟨58, true, (727257/1000000)⟩, ⟨48, true, (91809/200000)⟩, ⟨14, true, (121253/250000)⟩, ⟨39, true, (533173/1000000)⟩, ⟨37, true, (79637/200000)⟩, ⟨35, true, (13993/25000)⟩, ⟨34, true, (232697/500000)⟩, ⟨27, true, (323331/1000000)⟩, ⟨369, true, (25957/100000)⟩, ⟨168, true, (97301/500000)⟩, ⟨389, true, (59513/200000)⟩, ⟨157, true, (46841/250000)⟩, ⟨138, true, (298367/1000000)⟩, ⟨38, true, (169061/1000000)⟩, ⟨28, true, (45883/250000)⟩, ⟨257, true, (32209/200000)⟩, ⟨345, true, (350269/1000000)⟩, ⟨167, true, (11563/50000)⟩, ⟨17, true, (74753/250000)⟩, ⟨678, true, (51807/250000)⟩, ⟨468, true, (54609/200000)⟩, ⟨145, true, (55399/250000)⟩, ⟨139, true, (187609/500000)⟩, ⟨256, true, (24921/200000)⟩, ⟨56, true, (37689/200000)⟩, ⟨69, true, (165039/1000000)⟩, ⟨259, true, (95669/500000)⟩, ⟨479, true, (57759/500000)⟩, ⟨379, true, (43247/250000)⟩, ⟨247, true, (34777/200000)⟩, ⟨378, true, (35847/200000)⟩, ⟨57, true, (10397/40000)⟩, ⟨126, false, (88239/500000)⟩, ⟨169, true, (244939/1000000)⟩, ⟨246, true, (107747/500000)⟩, ⟨149, true, (104277/500000)⟩, ⟨359, true, (87219/500000)⟩, ⟨589, true, (57233/500000)⟩, ⟨59, true, (30141/250000)⟩, ⟨457, true, (2503/25000)⟩, ⟨347, true, (143329/1000000)⟩, ⟨235, true, (15947/62500)⟩, ⟨239, true, (35261/125000)⟩, ⟨234, true, (32167/200000)⟩, ⟨16, true, (67497/500000)⟩, ⟨26, true, (23589/250000)⟩, ⟨123, true, (308129/1000000)⟩, ⟨267, false, (89481/500000)⟩, ⟨237, true, (42733/250000)⟩, ⟨79, true, (138091/500000)⟩, ⟨78, false, (242179/500000)⟩, ⟨679, true, (41119/200000)⟩, ⟨579, true, (102689/1000000)⟩, ⟨567, false, (227247/1000000)⟩, ⟨57, false, (19823/50000)⟩, ⟨567, true, (18167/125000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 73, 77, 78, 79, 80, 81, 84, 88, 90, 91, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 65, [92, 40, 85], ⟨358, true, (73047/200000)⟩⟩, ⟨.polynomial 65, [93, 71, 41], ⟨578, false, (3743/20000)⟩⟩, ⟨.polynomial 102, [51, 89, 67], ⟨456, true, (42307/125000)⟩⟩, ⟨.polynomial 66, [91, 90, 30], ⟨146, true, (20863/50000)⟩⟩, ⟨.polynomial 67, [91, 41, 65], ⟨469, true, (414113/1000000)⟩⟩, ⟨.polynomial 68, [26, 90, 89], ⟨158, true, (93341/250000)⟩⟩, ⟨.polynomial 150, [71, 91, 35], ⟨568, true, (111391/250000)⟩⟩, ⟨.polynomial 69, [18, 90], ⟨248, true, (98437/500000)⟩⟩]
def state54 : List Endpoint := [⟨248, true, (98437/500000)⟩, ⟨568, true, (111391/250000)⟩, ⟨158, true, (93341/250000)⟩, ⟨469, true, (414113/1000000)⟩, ⟨146, true, (20863/50000)⟩, ⟨456, true, (42307/125000)⟩, ⟨578, false, (3743/20000)⟩, ⟨358, true, (73047/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 103, [36, 72], ⟨15, true, (18313/100000)⟩⟩, ⟨.polynomial 104, [10, 14], ⟨179, true, (49651/250000)⟩⟩, ⟨.polynomial 127, [73, 67], ⟨257, false, (275431/1000000)⟩⟩, ⟨.polynomial 128, [42], ⟨134, false, (194601/250000)⟩⟩, ⟨.polynomial 73, [38], ⟨135, false, (649731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [95, 107, 48, 68, 29, 66, 13], ⟨346, true, (136921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [96, 108, 49, 69, 29, 65, 60], ⟨356, true, (277501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [97, 109, 50, 70, 29, 73, 53], ⟨367, true, (107827/500000)⟩⟩]
def state55 : List Endpoint := [⟨367, true, (107827/500000)⟩, ⟨356, true, (277501/1000000)⟩, ⟨346, true, (136921/500000)⟩, ⟨135, false, (649731/1000000)⟩, ⟨134, false, (194601/250000)⟩, ⟨257, false, (275431/1000000)⟩, ⟨179, true, (49651/250000)⟩, ⟨15, true, (18313/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [98, 110, 51, 71, 57, 41, 78], ⟨567, true, (30709/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [96, 10, 114, 51, 94, 64], ⟨689, false, (71253/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [97, 103, 26, 59, 97], ⟨57, false, (94391/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [98, 104, 27, 60, 42, 18], ⟨378, true, (184469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [98, 39, 117, 74, 121, 76, 116], ⟨236, true, (7637/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [81, 50, 118, 119, 38, 45], ⟨26, true, (97321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [82, 51, 119, 120, 36, 45], ⟨36, true, (21783/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [83, 52, 120, 121, 64, 33], ⟨56, true, (37909/200000)⟩⟩]
def state56 : List Endpoint := [⟨56, true, (37909/200000)⟩, ⟨36, true, (21783/200000)⟩, ⟨26, true, (97321/1000000)⟩, ⟨236, true, (7637/62500)⟩, ⟨378, true, (184469/1000000)⟩, ⟨57, false, (94391/250000)⟩, ⟨689, false, (71253/125000)⟩, ⟨567, true, (30709/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [84, 53, 121, 122, 52, 33], ⟨16, true, (138553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [85, 54, 122, 123, 84, 32], ⟨69, true, (167401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [86, 55, 123, 124, 107, 118, 25], ⟨356, false, (205873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [87, 56, 124, 125, 8, 112], ⟨567, false, (107359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [88, 57, 125, 126, 107, 26], ⟨568, false, (568019/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, false⟩, [89, 58, 126, 127, 107, 113], ⟨168, false, (404307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [106, 26, 125, 74, 106], ⟨246, false, (308161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [107, 27, 126, 75, 67, 120, 117], ⟨569, true, (4473/31250)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (4473/31250)⟩, ⟨246, false, (308161/1000000)⟩, ⟨168, false, (404307/1000000)⟩, ⟨568, false, (568019/1000000)⟩, ⟨567, false, (107359/500000)⟩, ⟨356, false, (205873/500000)⟩, ⟨69, true, (167401/1000000)⟩, ⟨16, true, (138553/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨569, true, (4473/31250)⟩, ⟨246, false, (308161/1000000)⟩, ⟨168, false, (404307/1000000)⟩, ⟨568, false, (568019/1000000)⟩, ⟨567, false, (107359/500000)⟩, ⟨356, false, (205873/500000)⟩, ⟨69, true, (167401/1000000)⟩, ⟨16, true, (138553/1000000)⟩, ⟨56, true, (37909/200000)⟩, ⟨36, true, (21783/200000)⟩, ⟨26, true, (97321/1000000)⟩, ⟨236, true, (7637/62500)⟩, ⟨378, true, (184469/1000000)⟩, ⟨57, false, (94391/250000)⟩, ⟨689, false, (71253/125000)⟩, ⟨567, true, (30709/200000)⟩, ⟨367, true, (107827/500000)⟩, ⟨356, true, (277501/1000000)⟩, ⟨346, true, (136921/500000)⟩, ⟨135, false, (649731/1000000)⟩, ⟨134, false, (194601/250000)⟩, ⟨257, false, (275431/1000000)⟩, ⟨179, true, (49651/250000)⟩, ⟨15, true, (18313/100000)⟩, ⟨248, true, (98437/500000)⟩, ⟨158, true, (93341/250000)⟩, ⟨469, true, (414113/1000000)⟩, ⟨146, true, (20863/50000)⟩, ⟨456, true, (42307/125000)⟩, ⟨129, true, (430939/1000000)⟩, ⟨127, true, (92047/200000)⟩, ⟨258, false, (201251/250000)⟩, ⟨249, true, (68213/125000)⟩, ⟨124, true, (724149/1000000)⟩, ⟨89, true, (74459/125000)⟩, ⟨78, true, (98307/250000)⟩, ⟨58, true, (727257/1000000)⟩, ⟨48, true, (91809/200000)⟩, ⟨14, true, (121253/250000)⟩, ⟨39, true, (533173/1000000)⟩, ⟨35, true, (13993/25000)⟩, ⟨369, true, (25957/100000)⟩, ⟨168, true, (97301/500000)⟩, ⟨389, true, (59513/200000)⟩, ⟨157, true, (46841/250000)⟩, ⟨138, true, (298367/1000000)⟩, ⟨38, true, (169061/1000000)⟩, ⟨28, true, (45883/250000)⟩, ⟨167, true, (11563/50000)⟩, ⟨17, true, (74753/250000)⟩, ⟨678, true, (51807/250000)⟩, ⟨468, true, (54609/200000)⟩, ⟨145, true, (55399/250000)⟩, ⟨139, true, (187609/500000)⟩, ⟨256, true, (24921/200000)⟩, ⟨259, true, (95669/500000)⟩, ⟨247, true, (34777/200000)⟩, ⟨126, false, (88239/500000)⟩, ⟨169, true, (244939/1000000)⟩, ⟨149, true, (104277/500000)⟩, ⟨359, true, (87219/500000)⟩, ⟨59, true, (30141/250000)⟩, ⟨457, true, (2503/25000)⟩, ⟨347, true, (143329/1000000)⟩, ⟨239, true, (35261/125000)⟩, ⟨234, true, (32167/200000)⟩, ⟨123, true, (308129/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45, 47, 50, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 68, 71, 74, 75, 77, 78, 80, 81, 82, 84, 85, 88, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 88, 30, 56, 55, 89, 86], ⟨579, true, (52087/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [74, 59, 95, 96, 34, 33], ⟨246, true, (5471/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [75, 60, 96, 97, 98, 47, 45], ⟨368, true, (32729/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [76, 61, 97, 98, 80, 62], ⟨146, false, (250197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [76, 66, 96, 67, 15, 2, 58], ⟨267, true, (28323/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [77, 67, 97, 68, 69, 37, 60], ⟨279, true, (139411/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [78, 68, 98, 69, 47, 32, 6], ⟨679, true, (109917/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [78, 92, 19, 99, 47, 43], ⟨57, true, (260541/1000000)⟩⟩]
def state58 : List Endpoint := [⟨57, true, (260541/1000000)⟩, ⟨679, true, (109917/500000)⟩, ⟨279, true, (139411/500000)⟩, ⟨267, true, (28323/200000)⟩, ⟨146, false, (250197/500000)⟩, ⟨368, true, (32729/200000)⟩, ⟨246, true, (5471/25000)⟩, ⟨579, true, (52087/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [79, 93, 20, 100, 54, 88], ⟨78, false, (479827/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [80, 94, 21, 101, 48, 70, 43], ⟨79, true, (300277/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 58, 97, 98, 75, 76, 21], ⟨237, true, (10913/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 59, 98, 99, 44, 9], ⟨247, true, (175257/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [8, 60, 99, 100, 89, 69], ⟨127, false, (8547/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [9, 61, 100, 101, 14, 108], ⟨267, false, (176331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 62, 101, 102, 90, 43, 108], ⟨279, false, (200749/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [11, 63, 102, 103, 35, 106], ⟨137, false, (235891/500000)⟩⟩]
def state59 : List Endpoint := [⟨137, false, (235891/500000)⟩, ⟨279, false, (200749/500000)⟩, ⟨267, false, (176331/1000000)⟩, ⟨127, false, (8547/15625)⟩, ⟨247, true, (175257/1000000)⟩, ⟨237, true, (10913/62500)⟩, ⟨79, true, (300277/1000000)⟩, ⟨78, false, (479827/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [12, 64, 103, 104, 68, 44], ⟨457, true, (104087/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [13, 65, 104, 105, 76, 43], ⟨479, true, (28931/250000)⟩⟩, ⟨.polynomial 75, [28, 116, 13], ⟨27, true, (10373/31250)⟩⟩, ⟨.polynomial 76, [29, 25, 113], ⟨29, true, (178861/500000)⟩⟩, ⟨.polynomial 0, [29, 120, 38], ⟨34, true, (475757/1000000)⟩⟩, ⟨.polynomial 129, [30, 29, 38], ⟨35, true, (575961/1000000)⟩⟩, ⟨.polynomial 130, [31, 120, 38], ⟨37, true, (417569/1000000)⟩⟩, ⟨.polynomial 106, [15, 58, 108], ⟨58, true, (746769/1000000)⟩⟩]
def state60 : List Endpoint := [⟨58, true, (746769/1000000)⟩, ⟨37, true, (417569/1000000)⟩, ⟨35, true, (575961/1000000)⟩, ⟨34, true, (475757/1000000)⟩, ⟨29, true, (178861/500000)⟩, ⟨27, true, (10373/31250)⟩, ⟨479, true, (28931/250000)⟩, ⟨457, true, (104087/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 78, [31, 121, 66], ⟨18, true, (85231/200000)⟩⟩, ⟨.polynomial 107, [16, 123, 122], ⟨678, false, (293827/1000000)⟩⟩, ⟨.polynomial 79, [37, 121, 117], ⟨123, true, (9631/31250)⟩⟩, ⟨.polynomial 108, [25, 122, 54], ⟨124, true, (7291/10000)⟩⟩, ⟨.polynomial 80, [16, 22, 10], ⟨249, true, (569803/1000000)⟩⟩, ⟨.polynomial 82, [124, 24, 77], ⟨127, true, (3727/8000)⟩⟩, ⟨.polynomial 82, [17, 125, 25], ⟨167, false, (312393/1000000)⟩⟩, ⟨.polynomial 3, [123, 43, 116], ⟨358, true, (370469/1000000)⟩⟩]
def state61 : List Endpoint := [⟨358, true, (370469/1000000)⟩, ⟨167, false, (312393/1000000)⟩, ⟨127, true, (3727/8000)⟩, ⟨249, true, (569803/1000000)⟩, ⟨124, true, (7291/10000)⟩, ⟨123, true, (9631/31250)⟩, ⟨678, false, (293827/1000000)⟩, ⟨18, true, (85231/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨358, true, (370469/1000000)⟩, ⟨167, false, (312393/1000000)⟩, ⟨127, true, (3727/8000)⟩, ⟨249, true, (569803/1000000)⟩, ⟨124, true, (7291/10000)⟩, ⟨123, true, (9631/31250)⟩, ⟨678, false, (293827/1000000)⟩, ⟨18, true, (85231/200000)⟩, ⟨58, true, (746769/1000000)⟩, ⟨37, true, (417569/1000000)⟩, ⟨35, true, (575961/1000000)⟩, ⟨34, true, (475757/1000000)⟩, ⟨29, true, (178861/500000)⟩, ⟨27, true, (10373/31250)⟩, ⟨479, true, (28931/250000)⟩, ⟨457, true, (104087/1000000)⟩, ⟨137, false, (235891/500000)⟩, ⟨279, false, (200749/500000)⟩, ⟨267, false, (176331/1000000)⟩, ⟨237, true, (10913/62500)⟩, ⟨79, true, (300277/1000000)⟩, ⟨78, false, (479827/1000000)⟩, ⟨679, true, (109917/500000)⟩, ⟨279, true, (139411/500000)⟩, ⟨267, true, (28323/200000)⟩, ⟨146, false, (250197/500000)⟩, ⟨368, true, (32729/200000)⟩, ⟨579, true, (52087/500000)⟩, ⟨569, true, (4473/31250)⟩, ⟨246, false, (308161/1000000)⟩, ⟨168, false, (404307/1000000)⟩, ⟨568, false, (568019/1000000)⟩, ⟨567, false, (107359/500000)⟩, ⟨356, false, (205873/500000)⟩, ⟨236, true, (7637/62500)⟩, ⟨57, false, (94391/250000)⟩, ⟨689, false, (71253/125000)⟩, ⟨567, true, (30709/200000)⟩, ⟨367, true, (107827/500000)⟩, ⟨356, true, (277501/1000000)⟩, ⟨135, false, (649731/1000000)⟩, ⟨134, false, (194601/250000)⟩, ⟨257, false, (275431/1000000)⟩, ⟨179, true, (49651/250000)⟩, ⟨15, true, (18313/100000)⟩, ⟨248, true, (98437/500000)⟩, ⟨158, true, (93341/250000)⟩, ⟨146, true, (20863/50000)⟩, ⟨129, true, (430939/1000000)⟩, ⟨258, false, (201251/250000)⟩, ⟨78, true, (98307/250000)⟩, ⟨48, true, (91809/200000)⟩, ⟨14, true, (121253/250000)⟩, ⟨157, true, (46841/250000)⟩, ⟨138, true, (298367/1000000)⟩, ⟨28, true, (45883/250000)⟩, ⟨17, true, (74753/250000)⟩, ⟨678, true, (51807/250000)⟩, ⟨468, true, (54609/200000)⟩, ⟨145, true, (55399/250000)⟩, ⟨139, true, (187609/500000)⟩, ⟨359, true, (87219/500000)⟩, ⟨378, false, (54677/200000)⟩, ⟨169, false, (70729/200000)⟩, ⟨149, false, (7205205469/15625000000)⟩, ⟨138, false, (153591793379/250000000000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨45, false, (170307531191/250000000000)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 61, 63, 67, 69, 70, 76, 77, 79, 81, 82, 83, 84, 85, 92, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 84, [15, 82, 37], ⟨456, true, (43829/125000)⟩⟩, ⟨.polynomial 85, [83, 15, 23], ⟨469, true, (214279/500000)⟩⟩, ⟨.polynomial 132, [39, 82, 59], ⟨568, true, (453773/1000000)⟩⟩, ⟨.polynomial 133, [16, 95, 58, 96, 24], ⟨26, true, (99907/1000000)⟩⟩, ⟨.polynomial 87, [60, 96, 11, 97, 25], ⟨16, true, (140551/1000000)⟩⟩, ⟨.polynomial 7, [10, 50, 96, 9, 74], ⟨234, true, (33279/200000)⟩⟩, ⟨.polynomial 8, [0, 54, 11, 9, 78], ⟨239, true, (60437/200000)⟩⟩, ⟨.polynomial 9, [11, 96, 10, 97, 75], ⟨246, true, (223847/1000000)⟩⟩]
def state62 : List Endpoint := [⟨246, true, (223847/1000000)⟩, ⟨239, true, (60437/200000)⟩, ⟨234, true, (33279/200000)⟩, ⟨16, true, (140551/1000000)⟩, ⟨26, true, (99907/1000000)⟩, ⟨568, true, (453773/1000000)⟩, ⟨469, true, (214279/500000)⟩, ⟨456, true, (43829/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 12, [13, 8, 99, 96, 73], ⟨235, true, (52851/200000)⟩⟩, ⟨.polynomial 89, [68, 91, 8, 92, 34], ⟨457, true, (2127/20000)⟩⟩, ⟨.polynomial 135, [20, 91, 54, 71, 50], ⟨59, true, (131607/1000000)⟩⟩, ⟨.polynomial 16, [19, 95, 0, 96, 87], ⟨589, true, (119913/1000000)⟩⟩, ⟨.polynomial 136, [51, 39, 99, 40, 44], ⟨359, true, (19663/100000)⟩⟩, ⟨.polynomial 20, [17, 94, 61, 72, 83], ⟨149, true, (112113/500000)⟩⟩, ⟨.polynomial 109, [107, 40, 106, 52, 20], ⟨36, true, (30013/250000)⟩⟩, ⟨.polynomial 151, [49, 37, 104, 53, 33], ⟨369, true, (266077/1000000)⟩⟩]
def state63 : List Endpoint := [⟨369, true, (266077/1000000)⟩, ⟨36, true, (30013/250000)⟩, ⟨149, true, (112113/500000)⟩, ⟨359, true, (19663/100000)⟩, ⟨589, true, (119913/1000000)⟩, ⟨59, true, (131607/1000000)⟩, ⟨457, true, (2127/20000)⟩, ⟨235, true, (52851/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 91, [106, 14, 105, 63, 45], ⟨169, true, (255259/1000000)⟩⟩, ⟨.polynomial 91, [46, 80, 106, 64, 15], ⟨126, false, (81873/500000)⟩⟩, ⟨.polynomial 152, [47, 54, 107, 76, 16], ⟨268, false, (43829/125000)⟩⟩, ⟨.polynomial 138, [28, 99, 69, 106, 81], ⟨57, true, (34477/125000)⟩⟩, ⟨.polynomial 138, [29, 100, 70, 107, 55], ⟨378, true, (6241/31250)⟩⟩, ⟨.polynomial 153, [30, 48, 41, 108, 56], ⟨379, true, (94587/500000)⟩⟩, ⟨.polynomial 139, [41, 75, 24, 109, 38], ⟨257, true, (161179/1000000)⟩⟩, ⟨.polynomial 154, [42, 66, 25, 1, 40], ⟨137, true, (305877/1000000)⟩⟩]
def state64 : List Endpoint := [⟨137, true, (305877/1000000)⟩, ⟨257, true, (161179/1000000)⟩, ⟨379, true, (94587/500000)⟩, ⟨378, true, (6241/31250)⟩, ⟨57, true, (34477/125000)⟩, ⟨268, false, (43829/125000)⟩, ⟨126, false, (81873/500000)⟩, ⟨169, true, (255259/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 110, [26, 106, 48, 107, 25], ⟨247, true, (3617/20000)⟩⟩, ⟨.polynomial 140, [2, 68, 27, 52, 42], ⟨157, true, (40121/200000)⟩⟩, ⟨.polynomial 155, [2, 108, 64, 109, 27], ⟨347, true, (7763/50000)⟩⟩, ⟨.polynomial 111, [114, 49, 65, 54, 59], ⟨379, true, (199843/1000000)⟩⟩, ⟨.polynomial 112, [111, 50, 110, 71, 29], ⟨479, true, (124569/1000000)⟩⟩, ⟨.polynomial 23, [84, 29, 37, 120, 78], ⟨38, true, (34147/200000)⟩⟩, ⟨.polynomial 24, [33, 111, 78, 114, 94], ⟨259, true, (100913/500000)⟩⟩, ⟨.polynomial 115, [118, 123, 111, 16, 31, 124, 93], ⟨56, true, (198501/1000000)⟩⟩]
def state65 : List Endpoint := [⟨56, true, (198501/1000000)⟩, ⟨259, true, (100913/500000)⟩, ⟨38, true, (34147/200000)⟩, ⟨479, true, (124569/1000000)⟩, ⟨379, true, (199843/1000000)⟩, ⟨347, true, (7763/50000)⟩, ⟨157, true, (40121/200000)⟩, ⟨247, true, (3617/20000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 156, [75, 17, 4, 27, 92, 125, 48], ⟨69, true, (92019/500000)⟩⟩, ⟨.polynomial 116, [61, 88, 122, 41, 2, 125, 106], ⟨256, true, (66271/500000)⟩⟩, ⟨.polynomial 95, [122, 84, 8, 4, 121, 41, 109], ⟨137, true, (160673/500000)⟩⟩, ⟨.polynomial 157, [35, 31, 43, 69, 5, 1, 112], ⟨268, true, (92997/500000)⟩⟩, ⟨.polynomial 141, [1, 125, 79, 70, 8, 126, 54], ⟨139, true, (41251/100000)⟩⟩, ⟨.polynomial 117, [118, 12, 23, 14, 121, 39, 54], ⟨145, true, (29977/125000)⟩⟩, ⟨.polynomial 34, [49, 127, 133, 31, 23, 41, 116], ⟨346, true, (147569/500000)⟩⟩, ⟨.polynomial 158, [49, 128, 7, 32, 24, 8, 117], ⟨356, true, (4514/15625)⟩⟩]
def state66 : List Endpoint := [⟨356, true, (4514/15625)⟩, ⟨346, true, (147569/500000)⟩, ⟨145, true, (29977/125000)⟩, ⟨139, true, (41251/100000)⟩, ⟨268, true, (92997/500000)⟩, ⟨137, true, (160673/500000)⟩, ⟨256, true, (66271/500000)⟩, ⟨69, true, (92019/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨356, true, (4514/15625)⟩, ⟨346, true, (147569/500000)⟩, ⟨145, true, (29977/125000)⟩, ⟨139, true, (41251/100000)⟩, ⟨268, true, (92997/500000)⟩, ⟨137, true, (160673/500000)⟩, ⟨256, true, (66271/500000)⟩, ⟨69, true, (92019/500000)⟩, ⟨56, true, (198501/1000000)⟩, ⟨259, true, (100913/500000)⟩, ⟨38, true, (34147/200000)⟩, ⟨479, true, (124569/1000000)⟩, ⟨379, true, (199843/1000000)⟩, ⟨347, true, (7763/50000)⟩, ⟨157, true, (40121/200000)⟩, ⟨247, true, (3617/20000)⟩, ⟨378, true, (6241/31250)⟩, ⟨57, true, (34477/125000)⟩, ⟨268, false, (43829/125000)⟩, ⟨126, false, (81873/500000)⟩, ⟨169, true, (255259/1000000)⟩, ⟨369, true, (266077/1000000)⟩, ⟨36, true, (30013/250000)⟩, ⟨149, true, (112113/500000)⟩, ⟨359, true, (19663/100000)⟩, ⟨589, true, (119913/1000000)⟩, ⟨59, true, (131607/1000000)⟩, ⟨457, true, (2127/20000)⟩, ⟨235, true, (52851/200000)⟩, ⟨246, true, (223847/1000000)⟩, ⟨239, true, (60437/200000)⟩, ⟨234, true, (33279/200000)⟩, ⟨16, true, (140551/1000000)⟩, ⟨26, true, (99907/1000000)⟩, ⟨568, true, (453773/1000000)⟩, ⟨469, true, (214279/500000)⟩, ⟨358, true, (370469/1000000)⟩, ⟨167, false, (312393/1000000)⟩, ⟨127, true, (3727/8000)⟩, ⟨249, true, (569803/1000000)⟩, ⟨124, true, (7291/10000)⟩, ⟨123, true, (9631/31250)⟩, ⟨58, true, (746769/1000000)⟩, ⟨35, true, (575961/1000000)⟩, ⟨29, true, (178861/500000)⟩, ⟨137, false, (235891/500000)⟩, ⟨237, true, (10913/62500)⟩, ⟨78, false, (479827/1000000)⟩, ⟨679, true, (109917/500000)⟩, ⟨279, true, (139411/500000)⟩, ⟨267, true, (28323/200000)⟩, ⟨368, true, (32729/200000)⟩, ⟨579, true, (52087/500000)⟩, ⟨569, true, (4473/31250)⟩, ⟨168, false, (404307/1000000)⟩, ⟨568, false, (568019/1000000)⟩, ⟨567, false, (107359/500000)⟩, ⟨356, false, (205873/500000)⟩, ⟨57, false, (94391/250000)⟩, ⟨567, true, (30709/200000)⟩, ⟨367, true, (107827/500000)⟩, ⟨135, false, (649731/1000000)⟩, ⟨134, false, (194601/250000)⟩, ⟨257, false, (275431/1000000)⟩, ⟨179, true, (49651/250000)⟩, ⟨15, true, (18313/100000)⟩, ⟨158, true, (93341/250000)⟩, ⟨146, true, (20863/50000)⟩, ⟨129, true, (430939/1000000)⟩, ⟨78, true, (98307/250000)⟩, ⟨48, true, (91809/200000)⟩, ⟨14, true, (121253/250000)⟩, ⟨138, true, (298367/1000000)⟩, ⟨378, false, (54677/200000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (518003737147/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 48, 50, 52, 56, 59, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 102, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 96, [36, 44, 42, 30, 10, 9, 84], ⟨289, true, (48399/100000)⟩⟩, ⟨.polynomial 36, [102, 0, 99, 40, 71, 96, 86], ⟨468, true, (29501/100000)⟩⟩, ⟨.polynomial 159, [67, 97, 34, 11, 10, 70, 87], ⟨156, true, (137279/500000)⟩⟩, ⟨.polynomial 37, [102, 2, 72, 98, 101, 52, 88], ⟨678, true, (225433/1000000)⟩⟩, ⟨.polynomial 38, [75, 97, 94, 47, 104, 98, 79], ⟨17, true, (9549/31250)⟩⟩, ⟨.polynomial 97, [43, 29, 69, 33, 73, 98, 66], ⟨279, true, (283447/1000000)⟩⟩, ⟨.polynomial 41, [73, 99, 95, 100, 96, 6, 81], ⟨167, true, (236903/1000000)⟩⟩, ⟨.polynomial 41, [74, 100, 96, 101, 97, 7, 44], ⟨345, true, (182217/500000)⟩⟩]
def state67 : List Endpoint := [⟨345, true, (182217/500000)⟩, ⟨167, true, (236903/1000000)⟩, ⟨279, true, (283447/1000000)⟩, ⟨17, true, (9549/31250)⟩, ⟨678, true, (225433/1000000)⟩, ⟨156, true, (137279/500000)⟩, ⟨468, true, (29501/100000)⟩, ⟨289, true, (48399/100000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 142, [42, 11, 33, 100, 61, 80, 69], ⟨689, true, (370991/1000000)⟩⟩, ⟨.polynomial 118, [37, 99, 102, 49, 55, 11, 71], ⟨257, true, (6899/40000)⟩⟩, ⟨.polynomial 160, [10, 100, 70, 12, 103, 77, 66], ⟨134, true, (136679/250000)⟩⟩, ⟨.polynomial 119, [113, 45, 108, 19, 21, 17, 68], ⟨28, true, (202287/1000000)⟩⟩, ⟨.polynomial 143, [53, 46, 84, 18, 109, 9, 69], ⟨128, true, (497707/1000000)⟩⟩, ⟨.polynomial 144, [115, 100, 110, 30, 1, 106, 76], ⟨38, true, (96417/500000)⟩⟩, ⟨.polynomial 98, [55, 101, 1, 107, 111, 28, 77], ⟨138, true, (42481/125000)⟩⟩, ⟨.polynomial 145, [55, 67, 38, 5, 83, 42, 94], ⟨157, true, (202083/1000000)⟩⟩]
def state68 : List Endpoint := [⟨157, true, (202083/1000000)⟩, ⟨138, true, (42481/125000)⟩, ⟨38, true, (96417/500000)⟩, ⟨128, true, (497707/1000000)⟩, ⟨28, true, (202287/1000000)⟩, ⟨134, true, (136679/250000)⟩, ⟨257, true, (6899/40000)⟩, ⟨689, true, (370991/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 146, [67, 68, 7, 109, 37, 103, 72], ⟨389, true, (14213/40000)⟩⟩, ⟨.polynomial 44, [53, 49, 59, 109, 3, 14, 101], ⟨168, true, (4301/20000)⟩⟩, ⟨.polynomial 46, [49, 38, 7, 113, 59, 53, 98], ⟨369, true, (68851/250000)⟩⟩, ⟨.polynomial 99, [85, 0, 4, 72, 55, 39, 80], ⟨689, true, (378673/1000000)⟩⟩, ⟨.polynomial 147, [53, 119, 70], ⟨27, true, (167261/500000)⟩⟩, ⟨.polynomial 49, [43, 122, 22], ⟨34, true, (50819/100000)⟩⟩, ⟨.polynomial 148, [44, 30, 22], ⟨35, true, (607449/1000000)⟩⟩, ⟨.polynomial 50, [45, 122, 83], ⟨37, true, (214353/500000)⟩⟩]
def state69 : List Endpoint := [⟨37, true, (214353/500000)⟩, ⟨35, true, (607449/1000000)⟩, ⟨34, true, (50819/100000)⟩, ⟨27, true, (167261/500000)⟩, ⟨689, true, (378673/1000000)⟩, ⟨369, true, (68851/250000)⟩, ⟨168, true, (4301/20000)⟩, ⟨389, true, (14213/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨37, true, (214353/500000)⟩, ⟨35, true, (607449/1000000)⟩, ⟨34, true, (50819/100000)⟩, ⟨27, true, (167261/500000)⟩, ⟨689, true, (378673/1000000)⟩, ⟨369, true, (68851/250000)⟩, ⟨168, true, (4301/20000)⟩, ⟨389, true, (14213/40000)⟩, ⟨157, true, (202083/1000000)⟩, ⟨138, true, (42481/125000)⟩, ⟨38, true, (96417/500000)⟩, ⟨28, true, (202287/1000000)⟩, ⟨257, true, (6899/40000)⟩, ⟨345, true, (182217/500000)⟩, ⟨167, true, (236903/1000000)⟩, ⟨279, true, (283447/1000000)⟩, ⟨17, true, (9549/31250)⟩, ⟨678, true, (225433/1000000)⟩, ⟨156, true, (137279/500000)⟩, ⟨468, true, (29501/100000)⟩, ⟨145, true, (29977/125000)⟩, ⟨139, true, (41251/100000)⟩, ⟨268, true, (92997/500000)⟩, ⟨137, true, (160673/500000)⟩, ⟨256, true, (66271/500000)⟩, ⟨69, true, (92019/500000)⟩, ⟨259, true, (100913/500000)⟩, ⟨479, true, (124569/1000000)⟩, ⟨379, true, (199843/1000000)⟩, ⟨347, true, (7763/50000)⟩, ⟨247, true, (3617/20000)⟩, ⟨378, true, (6241/31250)⟩, ⟨57, true, (34477/125000)⟩, ⟨268, false, (43829/125000)⟩, ⟨126, false, (81873/500000)⟩, ⟨169, true, (255259/1000000)⟩, ⟨36, true, (30013/250000)⟩, ⟨359, true, (19663/100000)⟩, ⟨59, true, (131607/1000000)⟩, ⟨457, true, (2127/20000)⟩, ⟨235, true, (52851/200000)⟩, ⟨246, true, (223847/1000000)⟩, ⟨239, true, (60437/200000)⟩, ⟨234, true, (33279/200000)⟩, ⟨16, true, (140551/1000000)⟩, ⟨26, true, (99907/1000000)⟩, ⟨127, true, (3727/8000)⟩, ⟨123, true, (9631/31250)⟩, ⟨137, false, (235891/500000)⟩, ⟨237, true, (10913/62500)⟩, ⟨78, false, (479827/1000000)⟩, ⟨679, true, (109917/500000)⟩, ⟨267, true, (28323/200000)⟩, ⟨168, false, (404307/1000000)⟩, ⟨568, false, (568019/1000000)⟩, ⟨57, false, (94391/250000)⟩, ⟨567, true, (30709/200000)⟩, ⟨78, true, (98307/250000)⟩, ⟨378, false, (54677/200000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨18, false, (137069/200000)⟩, ⟨58, false, (53987/62500)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨24, false, (292128170749/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 62, 65, 69, 70, 71, 72, 74, 78, 79, 82, 83, 93, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 51, [36, 25, 5], ⟨39, true, (289747/500000)⟩⟩, ⟨.polynomial 53, [85, 17, 76], ⟨14, true, (30723/62500)⟩⟩, ⟨.polynomial 54, [87, 84, 21], ⟨48, true, (48101/100000)⟩⟩, ⟨.polynomial 56, [35, 60, 75], ⟨58, true, (190511/250000)⟩⟩, ⟨.polynomial 57, [48, 86, 10], ⟨18, true, (448601/1000000)⟩⟩, ⟨.polynomial 58, [88, 87, 22], ⟨78, true, (411433/1000000)⟩⟩, ⟨.polynomial 59, [88, 31, 10], ⟨89, true, (655711/1000000)⟩⟩, ⟨.polynomial 60, [37, 53, 82], ⟨124, true, (29589/40000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (29589/40000)⟩, ⟨89, true, (655711/1000000)⟩, ⟨78, true, (411433/1000000)⟩, ⟨18, true, (448601/1000000)⟩, ⟨58, true, (190511/250000)⟩, ⟨48, true, (48101/100000)⟩, ⟨14, true, (30723/62500)⟩, ⟨39, true, (289747/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 60, [73, 38, 83], ⟨127, false, (544571/1000000)⟩⟩, ⟨.polynomial 61, [39, 24, 36], ⟨249, true, (294433/500000)⟩⟩, ⟨.polynomial 101, [34, 90, 28], ⟨125, true, (5001/10000)⟩⟩, ⟨.polynomial 149, [35, 44, 65], ⟨258, false, (786109/1000000)⟩⟩, ⟨.polynomial 123, [92, 64, 26], ⟨127, true, (235759/500000)⟩⟩, ⟨.polynomial 62, [93, 92, 48], ⟨129, true, (441259/1000000)⟩⟩, ⟨.polynomial 124, [43, 37, 89], ⟨134, true, (284803/500000)⟩⟩, ⟨.polynomial 64, [44, 43, 42], ⟨349, true, (59959/125000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (59959/125000)⟩, ⟨134, true, (284803/500000)⟩, ⟨129, true, (441259/1000000)⟩, ⟨127, true, (235759/500000)⟩, ⟨258, false, (786109/1000000)⟩, ⟨125, true, (5001/10000)⟩, ⟨249, true, (294433/500000)⟩, ⟨127, false, (544571/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 65, [94, 47, 88], ⟨358, true, (24107/62500)⟩⟩, ⟨.polynomial 102, [56, 91, 73], ⟨456, true, (70579/200000)⟩⟩, ⟨.polynomial 66, [93, 92, 32], ⟨146, true, (422903/1000000)⟩⟩, ⟨.polynomial 161, [0, 38, 72], ⟨148, true, (156803/500000)⟩⟩, ⟨.polynomial 67, [94, 47, 71], ⟨469, true, (437403/1000000)⟩⟩, ⟨.polynomial 69, [18, 92], ⟨248, true, (41259/200000)⟩⟩, ⟨.polynomial 103, [38, 77], ⟨15, true, (19279/100000)⟩⟩, ⟨.polynomial 162, [44, 71], ⟨179, true, (22227/100000)⟩⟩]
def state72 : List Endpoint := [⟨179, true, (22227/100000)⟩, ⟨15, true, (19279/100000)⟩, ⟨248, true, (41259/200000)⟩, ⟨469, true, (437403/1000000)⟩, ⟨148, true, (156803/500000)⟩, ⟨146, true, (422903/1000000)⟩, ⟨456, true, (70579/200000)⟩, ⟨358, true, (24107/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 128, [44], ⟨134, false, (95023/125000)⟩⟩, ⟨.polynomial 73, [38], ⟨135, false, (317783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [96, 105, 51, 71, 28, 69, 10], ⟨346, true, (149337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [97, 106, 52, 72, 28, 67, 64], ⟨356, true, (302837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [98, 107, 53, 73, 28, 77, 56], ⟨367, true, (57361/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [97, 101, 23, 61, 97], ⟨57, false, (359359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [98, 102, 24, 62, 40, 13], ⟨378, true, (639/3125)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [98, 37, 113, 75, 117, 78, 112], ⟨236, true, (122201/1000000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (122201/1000000)⟩, ⟨378, true, (639/3125)⟩, ⟨57, false, (359359/1000000)⟩, ⟨367, true, (57361/250000)⟩, ⟨356, true, (302837/1000000)⟩, ⟨346, true, (149337/500000)⟩, ⟨135, false, (317783/500000)⟩, ⟨134, false, (95023/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨236, true, (122201/1000000)⟩, ⟨378, true, (639/3125)⟩, ⟨57, false, (359359/1000000)⟩, ⟨367, true, (57361/250000)⟩, ⟨356, true, (302837/1000000)⟩, ⟨346, true, (149337/500000)⟩, ⟨135, false, (317783/500000)⟩, ⟨134, false, (95023/125000)⟩, ⟨179, true, (22227/100000)⟩, ⟨15, true, (19279/100000)⟩, ⟨248, true, (41259/200000)⟩, ⟨469, true, (437403/1000000)⟩, ⟨148, true, (156803/500000)⟩, ⟨146, true, (422903/1000000)⟩, ⟨456, true, (70579/200000)⟩, ⟨134, true, (284803/500000)⟩, ⟨129, true, (441259/1000000)⟩, ⟨127, true, (235759/500000)⟩, ⟨258, false, (786109/1000000)⟩, ⟨125, true, (5001/10000)⟩, ⟨249, true, (294433/500000)⟩, ⟨127, false, (544571/1000000)⟩, ⟨124, true, (29589/40000)⟩, ⟨89, true, (655711/1000000)⟩, ⟨78, true, (411433/1000000)⟩, ⟨18, true, (448601/1000000)⟩, ⟨58, true, (190511/250000)⟩, ⟨14, true, (30723/62500)⟩, ⟨39, true, (289747/500000)⟩, ⟨37, true, (214353/500000)⟩, ⟨35, true, (607449/1000000)⟩, ⟨27, true, (167261/500000)⟩, ⟨369, true, (68851/250000)⟩, ⟨168, true, (4301/20000)⟩, ⟨389, true, (14213/40000)⟩, ⟨157, true, (202083/1000000)⟩, ⟨138, true, (42481/125000)⟩, ⟨38, true, (96417/500000)⟩, ⟨28, true, (202287/1000000)⟩, ⟨257, true, (6899/40000)⟩, ⟨167, true, (236903/1000000)⟩, ⟨17, true, (9549/31250)⟩, ⟨678, true, (225433/1000000)⟩, ⟨145, true, (29977/125000)⟩, ⟨268, true, (92997/500000)⟩, ⟨137, true, (160673/500000)⟩, ⟨256, true, (66271/500000)⟩, ⟨259, true, (100913/500000)⟩, ⟨479, true, (124569/1000000)⟩, ⟨347, true, (7763/50000)⟩, ⟨247, true, (3617/20000)⟩, ⟨57, true, (34477/125000)⟩, ⟨126, false, (81873/500000)⟩, ⟨169, true, (255259/1000000)⟩, ⟨359, true, (19663/100000)⟩, ⟨59, true, (131607/1000000)⟩, ⟨457, true, (2127/20000)⟩, ⟨246, true, (223847/1000000)⟩, ⟨239, true, (60437/200000)⟩, ⟨234, true, (33279/200000)⟩, ⟨123, true, (9631/31250)⟩, ⟨78, false, (479827/1000000)⟩, ⟨267, true, (28323/200000)⟩, ⟨378, false, (54677/200000)⟩, ⟨358, false, (91876958389/200000000000)⟩, ⟨345, false, (480562847571/1000000000000)⟩, ⟨129, false, (539644906289/1000000000000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨249, false, (99251681281/125000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨58, false, (53987/62500)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 52, 54, 55, 56, 58, 59, 61, 62, 64, 66, 67, 69, 70, 71, 73, 74, 75, 79, 82, 84, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [61, 42, 85, 86, 31, 38], ⟨26, true, (26011/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [62, 43, 86, 87, 30, 38], ⟨36, true, (60233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [63, 44, 87, 88, 53, 28], ⟨56, true, (201157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [64, 45, 88, 89, 44, 28], ⟨16, true, (36543/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [65, 46, 89, 90, 6, 79], ⟨567, false, (12627/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [75, 18, 88, 62, 75], ⟨246, false, (151259/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [76, 19, 89, 63, 25, 49], ⟨156, true, (71417/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [77, 20, 90, 64, 54, 86, 83], ⟨569, true, (149233/1000000)⟩⟩]
def state74 : List Endpoint := [⟨569, true, (149233/1000000)⟩, ⟨156, true, (71417/250000)⟩, ⟨246, false, (151259/500000)⟩, ⟨567, false, (12627/62500)⟩, ⟨16, true, (36543/250000)⟩, ⟨56, true, (201157/1000000)⟩, ⟨36, true, (60233/500000)⟩, ⟨26, true, (26011/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [78, 86, 25, 58, 78], ⟨147, false, (166053/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [30, 49, 71, 92, 79, 0], ⟨146, false, (494183/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 63, 92, 93, 32, 30], ⟨246, true, (228963/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [77, 64, 93, 94, 95, 47, 45], ⟨368, true, (45187/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [77, 68, 93, 61, 12, 1, 58], ⟨267, true, (73101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [78, 69, 94, 62, 71, 33, 60], ⟨279, true, (37367/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [79, 70, 95, 63, 46, 25, 6], ⟨679, true, (116461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [22, 93, 60, 64, 69, 94, 91], ⟨579, true, (105677/1000000)⟩⟩]
def state75 : List Endpoint := [⟨579, true, (105677/1000000)⟩, ⟨679, true, (116461/500000)⟩, ⟨279, true, (37367/125000)⟩, ⟨267, true, (73101/500000)⟩, ⟨368, true, (45187/250000)⟩, ⟨246, true, (228963/1000000)⟩, ⟨146, false, (494183/1000000)⟩, ⟨147, false, (166053/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [80, 91, 17, 97, 46, 42], ⟨57, true, (138623/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [81, 92, 18, 98, 54, 89], ⟨78, false, (237507/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [82, 93, 19, 99, 46, 73, 41], ⟨79, true, (328381/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [9, 59, 96, 97, 78, 79, 19], ⟨237, true, (44597/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [10, 60, 97, 98, 42, 9], ⟨247, true, (22787/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [11, 61, 98, 99, 91, 73], ⟨127, false, (1353/2500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [12, 62, 99, 100, 16, 105], ⟨267, false, (42789/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [13, 63, 100, 101, 92, 39, 105], ⟨279, false, (197311/500000)⟩⟩]
def state76 : List Endpoint := [⟨279, false, (197311/500000)⟩, ⟨267, false, (42789/250000)⟩, ⟨127, false, (1353/2500)⟩, ⟨247, true, (22787/125000)⟩, ⟨237, true, (44597/250000)⟩, ⟨79, true, (328381/1000000)⟩, ⟨78, false, (237507/500000)⟩, ⟨57, true, (138623/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨279, false, (197311/500000)⟩, ⟨267, false, (42789/250000)⟩, ⟨127, false, (1353/2500)⟩, ⟨247, true, (22787/125000)⟩, ⟨237, true, (44597/250000)⟩, ⟨79, true, (328381/1000000)⟩, ⟨78, false, (237507/500000)⟩, ⟨57, true, (138623/500000)⟩, ⟨579, true, (105677/1000000)⟩, ⟨679, true, (116461/500000)⟩, ⟨279, true, (37367/125000)⟩, ⟨267, true, (73101/500000)⟩, ⟨368, true, (45187/250000)⟩, ⟨146, false, (494183/1000000)⟩, ⟨569, true, (149233/1000000)⟩, ⟨156, true, (71417/250000)⟩, ⟨567, false, (12627/62500)⟩, ⟨16, true, (36543/250000)⟩, ⟨56, true, (201157/1000000)⟩, ⟨36, true, (60233/500000)⟩, ⟨26, true, (26011/250000)⟩, ⟨236, true, (122201/1000000)⟩, ⟨378, true, (639/3125)⟩, ⟨57, false, (359359/1000000)⟩, ⟨367, true, (57361/250000)⟩, ⟨356, true, (302837/1000000)⟩, ⟨346, true, (149337/500000)⟩, ⟨135, false, (317783/500000)⟩, ⟨134, false, (95023/125000)⟩, ⟨179, true, (22227/100000)⟩, ⟨15, true, (19279/100000)⟩, ⟨248, true, (41259/200000)⟩, ⟨148, true, (156803/500000)⟩, ⟨146, true, (422903/1000000)⟩, ⟨456, true, (70579/200000)⟩, ⟨134, true, (284803/500000)⟩, ⟨129, true, (441259/1000000)⟩, ⟨127, true, (235759/500000)⟩, ⟨258, false, (786109/1000000)⟩, ⟨78, true, (411433/1000000)⟩, ⟨14, true, (30723/62500)⟩, ⟨168, true, (4301/20000)⟩, ⟨157, true, (202083/1000000)⟩, ⟨138, true, (42481/125000)⟩, ⟨28, true, (202287/1000000)⟩, ⟨257, true, (6899/40000)⟩, ⟨167, true, (236903/1000000)⟩, ⟨145, true, (29977/125000)⟩, ⟨268, true, (92997/500000)⟩, ⟨137, true, (160673/500000)⟩, ⟨256, true, (66271/500000)⟩, ⟨479, true, (124569/1000000)⟩, ⟨359, true, (19663/100000)⟩, ⟨234, true, (33279/200000)⟩, ⟨378, false, (54677/200000)⟩, ⟨128, false, (96518034077/125000000000)⟩, ⟨125, false, (29131333349/40000000000)⟩, ⟨124, false, (204605204691/250000000000)⟩, ⟨89, false, (53987/62500)⟩, ⟨58, false, (53987/62500)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 48, 51, 57, 59, 60, 62, 63, 64, 67, 68, 69, 70, 72, 78, 83, 87, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [13, 46, 64, 65, 35, 26], ⟨347, true, (163401/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [14, 47, 65, 66, 29, 68], ⟨137, false, (228283/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [15, 48, 66, 67, 49, 36], ⟨457, true, (111541/1000000)⟩⟩, ⟨.polynomial 74, [23, 21, 53], ⟨25, true, (437743/1000000)⟩⟩, ⟨.polynomial 75, [24, 77, 15], ⟨27, true, (171623/500000)⟩⟩, ⟨.polynomial 129, [24, 23, 30], ⟨35, true, (31223/50000)⟩⟩, ⟨.polynomial 130, [25, 79, 30], ⟨37, true, (44291/100000)⟩⟩, ⟨.polynomial 106, [14, 46, 69], ⟨58, true, (781679/1000000)⟩⟩]
def state77 : List Endpoint := [⟨58, true, (781679/1000000)⟩, ⟨37, true, (44291/100000)⟩, ⟨35, true, (31223/50000)⟩, ⟨27, true, (171623/500000)⟩, ⟨25, true, (437743/1000000)⟩, ⟨457, true, (111541/1000000)⟩, ⟨137, false, (228283/500000)⟩, ⟨347, true, (163401/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 78, [25, 80, 49], ⟨18, true, (227111/500000)⟩⟩, ⟨.polynomial 107, [15, 82, 81], ⟨678, false, (144507/500000)⟩⟩, ⟨.polynomial 79, [31, 80, 77], ⟨123, true, (308201/1000000)⟩⟩, ⟨.polynomial 163, [14, 56, 8], ⟨245, true, (58289/125000)⟩⟩, ⟨.polynomial 164, [15, 49, 77], ⟨124, true, (373407/500000)⟩⟩, ⟨.polynomial 80, [16, 23, 64], ⟨249, true, (605801/1000000)⟩⟩, ⟨.polynomial 81, [64, 84, 29], ⟨125, true, (51121/100000)⟩⟩, ⟨.polynomial 82, [85, 26, 61], ⟨127, true, (95221/200000)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (95221/200000)⟩, ⟨125, true, (51121/100000)⟩, ⟨249, true, (605801/1000000)⟩, ⟨124, true, (373407/500000)⟩, ⟨245, true, (58289/125000)⟩, ⟨123, true, (308201/1000000)⟩, ⟨678, false, (144507/500000)⟩, ⟨18, true, (227111/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 82, [18, 86, 27], ⟨167, false, (150999/500000)⟩⟩, ⟨.polynomial 131, [16, 66, 82], ⟨134, true, (577747/1000000)⟩⟩, ⟨.polynomial 3, [86, 40, 80], ⟨358, true, (4881/12500)⟩⟩, ⟨.polynomial 165, [72, 4, 8, 7, 76], ⟨235, true, (279539/1000000)⟩⟩, ⟨.polynomial 7, [9, 51, 91, 7, 75], ⟨234, true, (172291/1000000)⟩⟩, ⟨.polynomial 8, [0, 57, 10, 7, 78], ⟨239, true, (5016/15625)⟩⟩, ⟨.polynomial 135, [16, 85, 52, 74, 49], ⟨59, true, (151019/1000000)⟩⟩, ⟨.polynomial 166, [17, 31, 0, 91, 46], ⟨359, true, (111359/500000)⟩⟩]
def state79 : List Endpoint := [⟨359, true, (111359/500000)⟩, ⟨59, true, (151019/1000000)⟩, ⟨239, true, (5016/15625)⟩, ⟨234, true, (172291/1000000)⟩, ⟨235, true, (279539/1000000)⟩, ⟨358, true, (4881/12500)⟩, ⟨134, true, (577747/1000000)⟩, ⟨167, false, (150999/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 167, [4, 87, 9, 0, 51], ⟨259, true, (55011/250000)⟩⟩, ⟨.polynomial 136, [50, 33, 93, 39, 41], ⟨359, true, (2271/10000)⟩⟩, ⟨.polynomial 20, [13, 89, 62, 73, 82], ⟨149, true, (60167/250000)⟩⟩, ⟨.polynomial 168, [94, 59, 70, 60, 55], ⟨168, true, (227429/1000000)⟩⟩, ⟨.polynomial 169, [101, 76, 100, 39, 18], ⟨26, true, (21379/200000)⟩⟩, ⟨.polynomial 109, [102, 41, 101, 53, 19], ⟨36, true, (131993/1000000)⟩⟩, ⟨.polynomial 170, [103, 2, 102, 76, 20], ⟨16, true, (74707/500000)⟩⟩, ⟨.polynomial 171, [26, 93, 70, 76, 54], ⟨278, true, (143149/500000)⟩⟩]
def state80 : List Endpoint := [⟨278, true, (143149/500000)⟩, ⟨16, true, (74707/500000)⟩, ⟨36, true, (131993/1000000)⟩, ⟨26, true, (21379/200000)⟩, ⟨168, true, (227429/1000000)⟩, ⟨149, true, (60167/250000)⟩, ⟨359, true, (2271/10000)⟩, ⟨259, true, (55011/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨278, true, (143149/500000)⟩, ⟨16, true, (74707/500000)⟩, ⟨36, true, (131993/1000000)⟩, ⟨26, true, (21379/200000)⟩, ⟨149, true, (60167/250000)⟩, ⟨359, true, (2271/10000)⟩, ⟨259, true, (55011/250000)⟩, ⟨239, true, (5016/15625)⟩, ⟨235, true, (279539/1000000)⟩, ⟨358, true, (4881/12500)⟩, ⟨134, true, (577747/1000000)⟩, ⟨167, false, (150999/500000)⟩, ⟨127, true, (95221/200000)⟩, ⟨124, true, (373407/500000)⟩, ⟨123, true, (308201/1000000)⟩, ⟨18, true, (227111/500000)⟩, ⟨58, true, (781679/1000000)⟩, ⟨37, true, (44291/100000)⟩, ⟨25, true, (437743/1000000)⟩, ⟨137, false, (228283/500000)⟩, ⟨279, false, (197311/500000)⟩, ⟨267, false, (42789/250000)⟩, ⟨127, false, (1353/2500)⟩, ⟨237, true, (44597/250000)⟩, ⟨79, true, (328381/1000000)⟩, ⟨579, true, (105677/1000000)⟩, ⟨679, true, (116461/500000)⟩, ⟨267, true, (73101/500000)⟩, ⟨569, true, (149233/1000000)⟩, ⟨567, false, (12627/62500)⟩, ⟨236, true, (122201/1000000)⟩, ⟨57, false, (359359/1000000)⟩, ⟨367, true, (57361/250000)⟩, ⟨135, false, (317783/500000)⟩, ⟨134, false, (95023/125000)⟩, ⟨179, true, (22227/100000)⟩, ⟨15, true, (19279/100000)⟩, ⟨146, true, (422903/1000000)⟩, ⟨129, true, (441259/1000000)⟩, ⟨258, false, (786109/1000000)⟩, ⟨78, true, (411433/1000000)⟩, ⟨14, true, (30723/62500)⟩, ⟨157, true, (202083/1000000)⟩, ⟨138, true, (42481/125000)⟩, ⟨28, true, (202287/1000000)⟩, ⟨145, true, (29977/125000)⟩, ⟨378, false, (54677/200000)⟩, ⟨89, false, (53987/62500)⟩, ⟨58, false, (53987/62500)⟩, ⟨35, false, (10140850981/12500000000)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 6, 7, 10, 12, 13, 14, 15, 16, 19, 21, 23, 24, 25, 28, 30, 32, 33, 34, 36, 37, 40, 41, 43, 46, 48, 53, 55, 56, 59, 60, 61, 62, 65, 68, 70, 71, 72, 74, 75, 76, 79, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 138, [17, 51, 40, 56, 46], ⟨57, true, (29063/100000)⟩⟩, ⟨.polynomial 153, [18, 26, 25, 57, 32], ⟨379, true, (215229/1000000)⟩⟩, ⟨.polynomial 139, [25, 44, 14, 58, 21], ⟨257, true, (175937/1000000)⟩⟩, ⟨.polynomial 154, [26, 38, 15, 1, 23], ⟨137, true, (180073/500000)⟩⟩, ⟨.polynomial 110, [16, 57, 31, 58, 15], ⟨247, true, (95819/500000)⟩⟩, ⟨.polynomial 140, [2, 40, 17, 30, 25], ⟨157, true, (226593/1000000)⟩⟩, ⟨.polynomial 155, [2, 59, 38, 60, 17], ⟨347, true, (181563/1000000)⟩⟩, ⟨.polynomial 111, [63, 33, 39, 32, 36], ⟨379, true, (113617/500000)⟩⟩]
def state81 : List Endpoint := [⟨379, true, (113617/500000)⟩, ⟨347, true, (181563/1000000)⟩, ⟨157, true, (226593/1000000)⟩, ⟨247, true, (95819/500000)⟩, ⟨137, true, (180073/500000)⟩, ⟨257, true, (175937/1000000)⟩, ⟨379, true, (215229/1000000)⟩, ⟨57, true, (29063/100000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 112, [62, 34, 61, 43, 19], ⟨479, true, (5607/40000)⟩⟩, ⟨.polynomial 23, [53, 18, 25, 68, 48], ⟨38, true, (48239/250000)⟩⟩, ⟨.polynomial 172, [17, 45, 48, 2, 30], ⟨139, true, (54363/125000)⟩⟩, ⟨.polynomial 93, [25, 27, 54, 29, 70, 47, 60], ⟨128, true, (100487/200000)⟩⟩, ⟨.polynomial 115, [68, 72, 63, 14, 21, 73, 58], ⟨56, true, (209371/1000000)⟩⟩, ⟨.polynomial 156, [48, 15, 5, 14, 2, 74, 32], ⟨69, true, (227209/1000000)⟩⟩, ⟨.polynomial 116, [42, 58, 71, 30, 20, 74, 61], ⟨256, true, (71399/500000)⟩⟩, ⟨.polynomial 173, [48, 62, 67, 5, 20, 30, 31], ⟨139, false, (547409/1000000)⟩⟩]
def state82 : List Endpoint := [⟨139, false, (547409/1000000)⟩, ⟨256, true, (71399/500000)⟩, ⟨69, true, (227209/1000000)⟩, ⟨56, true, (209371/1000000)⟩, ⟨128, true, (100487/200000)⟩, ⟨139, true, (54363/125000)⟩, ⟨38, true, (48239/250000)⟩, ⟨479, true, (5607/40000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 174, [51, 6, 8, 31, 5, 56, 63], ⟨137, true, (37629/100000)⟩⟩, ⟨.polynomial 175, [10, 55, 8, 31, 9, 30, 39], ⟨349, true, (270713/500000)⟩⟩, ⟨.polynomial 176, [74, 21, 17, 48, 35, 3, 39], ⟨35, true, (635111/1000000)⟩⟩, ⟨.polynomial 177, [29, 76, 23, 49, 1, 77, 3], ⟨246, true, (243863/1000000)⟩⟩, ⟨.polynomial 178, [53, 41, 14, 50, 76, 78, 3], ⟨256, false, (192517/1000000)⟩⟩, ⟨.polynomial 141, [4, 78, 56, 51, 13, 79, 42], ⟨139, true, (121657/250000)⟩⟩, ⟨.polynomial 141, [5, 79, 57, 52, 14, 80, 6], ⟨267, true, (152151/1000000)⟩⟩, ⟨.polynomial 179, [68, 80, 75, 3, 78, 81, 2], ⟨149, true, (139289/500000)⟩⟩]
def state83 : List Endpoint := [⟨149, true, (139289/500000)⟩, ⟨267, true, (152151/1000000)⟩, ⟨139, true, (121657/250000)⟩, ⟨256, false, (192517/1000000)⟩, ⟨246, true, (243863/1000000)⟩, ⟨35, true, (635111/1000000)⟩, ⟨349, true, (270713/500000)⟩, ⟨137, true, (37629/100000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨149, true, (139289/500000)⟩, ⟨267, true, (152151/1000000)⟩, ⟨139, true, (121657/250000)⟩, ⟨256, false, (192517/1000000)⟩, ⟨35, true, (635111/1000000)⟩, ⟨69, true, (227209/1000000)⟩, ⟨56, true, (209371/1000000)⟩, ⟨128, true, (100487/200000)⟩, ⟨379, true, (113617/500000)⟩, ⟨157, true, (226593/1000000)⟩, ⟨247, true, (95819/500000)⟩, ⟨257, true, (175937/1000000)⟩, ⟨278, true, (143149/500000)⟩, ⟨36, true, (131993/1000000)⟩, ⟨26, true, (21379/200000)⟩, ⟨359, true, (2271/10000)⟩, ⟨259, true, (55011/250000)⟩, ⟨239, true, (5016/15625)⟩, ⟨235, true, (279539/1000000)⟩, ⟨127, true, (95221/200000)⟩, ⟨124, true, (373407/500000)⟩, ⟨37, true, (44291/100000)⟩, ⟨137, false, (228283/500000)⟩, ⟨279, false, (197311/500000)⟩, ⟨237, true, (44597/250000)⟩, ⟨579, true, (105677/1000000)⟩, ⟨135, false, (317783/500000)⟩, ⟨134, false, (95023/125000)⟩, ⟨146, true, (422903/1000000)⟩, ⟨78, true, (411433/1000000)⟩, ⟨14, true, (30723/62500)⟩, ⟨58, false, (53987/62500)⟩, ⟨29, false, (238455451627/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 5, 10, 11, 12, 16, 18, 19, 21, 24, 26, 27, 29, 30, 31, 32, 36, 37, 41, 43, 44, 47, 49, 57, 58, 61, 64, 65, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 180, [9, 38, 25, 39, 34, 1, 3], ⟨179, true, (234011/1000000)⟩⟩, ⟨.polynomial 181, [35, 25, 3, 12, 16, 20, 27], ⟨279, true, (82733/250000)⟩⟩, ⟨.polynomial 117, [36, 12, 2, 13, 38, 21, 25], ⟨145, true, (140783/500000)⟩⟩, ⟨.polynomial 182, [2, 43, 11, 10, 5, 15, 25], ⟨289, true, (301439/500000)⟩⟩, ⟨.polynomial 158, [8, 42, 10, 21, 17, 20, 36], ⟨356, true, (81421/250000)⟩⟩, ⟨.polynomial 183, [18, 3, 47, 22, 26, 43, 37], ⟨367, true, (240561/1000000)⟩⟩, ⟨.polynomial 37, [48, 2, 35, 44, 47, 4, 38], ⟨678, true, (262329/1000000)⟩⟩, ⟨.polynomial 184, [11, 42, 44, 37, 28, 4, 34], ⟨57, true, (150943/500000)⟩⟩]
def state84 : List Endpoint := [⟨57, true, (150943/500000)⟩, ⟨678, true, (262329/1000000)⟩, ⟨367, true, (240561/1000000)⟩, ⟨356, true, (81421/250000)⟩, ⟨289, true, (301439/500000)⟩, ⟨145, true, (140783/500000)⟩, ⟨279, true, (82733/250000)⟩, ⟨179, true, (234011/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 118, [26, 43, 45, 28, 32, 5, 35], ⟨257, true, (47909/250000)⟩⟩, ⟨.polynomial 160, [4, 44, 3, 6, 46, 37, 36], ⟨567, true, (180683/1000000)⟩⟩, ⟨.polynomial 56, [2, 41, 43], ⟨78, false, (234453/500000)⟩⟩, ⟨.polynomial 58, [53, 52, 0], ⟨678, false, (141453/500000)⟩⟩, ⟨.polynomial 150, [2, 45, 5], ⟨568, true, (134003/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [45, 51, 18, 27, 5, 4, 38], ⟨567, true, (184891/1000000)⟩⟩]
def state85 : List Endpoint := [⟨567, true, (184891/1000000)⟩, ⟨568, true, (134003/250000)⟩, ⟨678, false, (141453/500000)⟩, ⟨78, false, (234453/500000)⟩, ⟨567, true, (180683/1000000)⟩, ⟨257, true, (47909/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨58, false, (53987/62500)⟩, ⟨568, true, (134003/250000)⟩, ⟨68, true, (93/1000)⟩, ⟨56, true, (209371/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨567, true, (184891/1000000)⟩, ⟨678, false, (141453/500000)⟩]
def zeroTest : BaryTest := ⟨(0,8,5),6,6,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-3895677/5398700000) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate85 (⟨58, false, (53987/62500)⟩) (by decide +kernel), hstate85 (⟨568, true, (134003/250000)⟩) (by decide +kernel), hstate85 (⟨68, true, (93/1000)⟩) (by decide +kernel), hstate85 (⟨56, true, (209371/1000000)⟩) (by decide +kernel), hstate85 (⟨67, true, (93/1000)⟩) (by decide +kernel), hstate85 (⟨567, true, (184891/1000000)⟩) (by decide +kernel), hstate85 (⟨678, false, (141453/500000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmmp
