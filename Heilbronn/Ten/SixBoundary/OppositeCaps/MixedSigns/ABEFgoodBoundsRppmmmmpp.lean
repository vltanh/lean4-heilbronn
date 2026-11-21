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

/-! The scalar contradiction of the AB/EF route BoundsRppmmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmmmpp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht5 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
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

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨12, false, (99844731/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,1) true (99844731/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((99844731/251000000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (-1,[14, 127]), (1,[17, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 67, 79, 69, 18], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [77, 66, 75, 71, 16], ⟨56, true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [90, 54, 84, 64, 24], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [64, 59, 62, 60, 8], ⟨234, true, (54067/500000)⟩⟩, ⟨.polynomial 4, [61, 52, 59, 55, 8], ⟨246, true, (6353/40000)⟩⟩, ⟨.polynomial 5, [93, 46, 85, 64, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [67, 50, 65, 52, 18], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 7, [94, 38, 80, 64, 23], ⟨247, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨246, true, (6353/40000)⟩, ⟨234, true, (54067/500000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 50, 88, 62, 19], ⟨57, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [89, 35, 8, 49, 10], ⟨59, true, (53977/500000)⟩⟩, ⟨.polynomial 10, [71, 36, 59, 53, 16], ⟨139, true, (3551/20000)⟩⟩, ⟨.polynomial 11, [68, 37, 60, 47, 17], ⟨149, true, (59389/500000)⟩⟩, ⟨.polynomial 12, [6, 46, 82, 56, 27], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [10, 39, 62, 53, 13], ⟨259, true, (129707/1000000)⟩⟩, ⟨.polynomial 14, [40, 102, 63, 94, 0, 93, 32], ⟨125, true, (284111/1000000)⟩⟩, ⟨.polynomial 15, [77, 88, 57, 102, 69, 96, 32], ⟨237, true, (113337/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (113337/1000000)⟩, ⟨125, true, (284111/1000000)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (59389/500000)⟩, ⟨139, true, (3551/20000)⟩, ⟨59, true, (53977/500000)⟩, ⟨57, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 87, 64, 91, 65, 90, 39], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 17, [56, 87, 55, 16, 10, 15, 36], ⟨168, true, (24729/250000)⟩⟩, ⟨.polynomial 18, [44, 14, 7, 76, 58, 75, 19], ⟨249, true, (288899/1000000)⟩⟩, ⟨.polynomial 19, [94, 73, 50, 105, 92, 4, 28], ⟨17, true, (113501/1000000)⟩⟩, ⟨.polynomial 20, [100, 69, 60, 105, 10, 81, 26], ⟨39, true, (11983/40000)⟩⟩, ⟨.polynomial 21, [101, 69, 61, 105, 11, 81, 39], ⟨256, true, (29943/250000)⟩⟩, ⟨.polynomial 22, [62, 105, 12, 6, 1, 76, 41], ⟨279, true, (26911/200000)⟩⟩, ⟨.polynomial 23, [49, 82, 12, 76, 63, 73, 24], ⟨289, true, (155193/1000000)⟩⟩]
def state2 : List Endpoint := [⟨289, true, (155193/1000000)⟩, ⟨279, true, (26911/200000)⟩, ⟨256, true, (29943/250000)⟩, ⟨39, true, (11983/40000)⟩, ⟨17, true, (113501/1000000)⟩, ⟨249, true, (288899/1000000)⟩, ⟨168, true, (24729/250000)⟩, ⟨169, true, (112813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 0, 89, 5, 96, 72, 44], ⟨468, true, (30309/250000)⟩⟩, ⟨.polynomial 25, [91, 1, 88, 73, 90, 2, 45], ⟨678, true, (47679/500000)⟩⟩, ⟨.polynomial 26, [83, 63, 14, 10, 75, 71, 33], ⟨137, true, (59299/500000)⟩⟩, ⟨.polynomial 27, [107, 55, 14, 100, 21, 62, 41], ⟨347, true, (47159/500000)⟩⟩, ⟨.polynomial 28, [85, 52, 16, 82, 77, 63, 35], ⟨157, true, (57921/500000)⟩⟩, ⟨.polynomial 29, [25, 12, 75, 77, 90, 58, 37], ⟨369, true, (149139/1000000)⟩⟩, ⟨.polynomial 30, [114, 104, 25], ⟨24, true, (13793/40000)⟩⟩, ⟨.polynomial 31, [115, 29, 9], ⟨25, true, (66589/200000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (66589/200000)⟩, ⟨24, true, (13793/40000)⟩, ⟨369, true, (149139/1000000)⟩, ⟨157, true, (57921/500000)⟩, ⟨347, true, (47159/500000)⟩, ⟨137, true, (59299/500000)⟩, ⟨678, true, (47679/500000)⟩, ⟨468, true, (30309/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (66589/200000)⟩, ⟨24, true, (13793/40000)⟩, ⟨369, true, (149139/1000000)⟩, ⟨157, true, (57921/500000)⟩, ⟨347, true, (47159/500000)⟩, ⟨137, true, (59299/500000)⟩, ⟨678, true, (47679/500000)⟩, ⟨468, true, (30309/250000)⟩, ⟨279, true, (26911/200000)⟩, ⟨256, true, (29943/250000)⟩, ⟨17, true, (113501/1000000)⟩, ⟨168, true, (24729/250000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (113337/1000000)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (59389/500000)⟩, ⟨139, true, (3551/20000)⟩, ⟨59, true, (53977/500000)⟩, ⟨57, true, (120173/1000000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨56, true, (120173/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨12, false, (99844731/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 83, 86, 89, 91, 93, 96, 97, 98, 99, 100, 102, 105, 106, 109, 110, 111, 112, 114, 116, 117, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [41, 19, 61], ⟨37, false, (331661/500000)⟩⟩, ⟨.polynomial 33, [82, 73, 3], ⟨39, true, (335139/1000000)⟩⟩, ⟨.polynomial 34, [80, 21, 58], ⟨45, true, (306173/1000000)⟩⟩, ⟨.polynomial 35, [81, 13, 55], ⟨14, true, (299501/1000000)⟩⟩, ⟨.polynomial 36, [83, 77, 11], ⟨48, true, (76809/250000)⟩⟩, ⟨.polynomial 37, [79, 78, 11], ⟨78, true, (140679/500000)⟩⟩, ⟨.polynomial 38, [19, 74, 67], ⟨235, true, (299337/1000000)⟩⟩, ⟨.polynomial 39, [27, 15, 56], ⟨249, true, (21733/62500)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (21733/62500)⟩, ⟨235, true, (299337/1000000)⟩, ⟨78, true, (140679/500000)⟩, ⟨48, true, (76809/250000)⟩, ⟨14, true, (299501/1000000)⟩, ⟨45, true, (306173/1000000)⟩, ⟨39, true, (335139/1000000)⟩, ⟨37, false, (331661/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [75, 74, 20], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 41, [4, 54], ⟨248, true, (100009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [54, 19, 32, 95, 85, 1, 58], ⟨169, true, (25769/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 77, 83, 96, 94, 4, 71], ⟨356, true, (35199/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 78, 84, 97, 92, 25, 70], ⟨367, true, (25519/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 79, 85, 98, 32, 81, 59], ⟨567, true, (19511/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 2, 36, 95, 9, 77, 69], ⟨468, true, (89517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 76, 34, 95, 10, 78, 70], ⟨478, true, (115731/1000000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (115731/1000000)⟩, ⟨468, true, (89517/500000)⟩, ⟨567, true, (19511/200000)⟩, ⟨367, true, (25519/200000)⟩, ⟨356, true, (35199/100000)⟩, ⟨169, true, (25769/200000)⟩, ⟨248, true, (100009/1000000)⟩, ⟨129, true, (298813/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [15, 3, 90, 97, 39, 78, 19], ⟨156, true, (38787/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [55, 69, 27, 95, 62, 60], ⟨27, false, (568689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [56, 70, 28, 96, 19, 87], ⟨247, true, (128303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [56, 4, 92, 98, 16, 96], ⟨56, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [56, 67, 14, 39, 107, 13, 90], ⟨237, true, (79617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 32, 94, 97, 108, 92, 91], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [56, 83, 90, 1, 109, 63], ⟨37, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [57, 84, 91, 2, 23, 106], ⟨57, true, (25367/200000)⟩⟩]
def state6 : List Endpoint := [⟨57, true, (25367/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨236, true, (28993/250000)⟩, ⟨237, true, (79617/500000)⟩, ⟨56, true, (123529/1000000)⟩, ⟨247, true, (128303/1000000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨156, true, (38787/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [58, 85, 92, 3, 108, 22, 42], ⟨79, true, (78569/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [59, 86, 93, 4, 16, 42, 73], ⟨179, true, (64431/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 85, 93, 4, 40, 86, 74], ⟨569, true, (124381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 83, 95, 8, 93, 77, 0], ⟨679, true, (1936/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [57, 11, 95, 37, 98, 43, 49], ⟨368, true, (94669/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [56, 18, 95, 96, 98, 21], ⟨246, true, (170043/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 19, 96, 97, 61, 46], ⟨146, false, (285481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 83, 36, 35, 91, 85, 79], ⟨579, true, (22547/200000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (22547/200000)⟩, ⟨146, false, (285481/500000)⟩, ⟨246, true, (170043/1000000)⟩, ⟨368, true, (94669/1000000)⟩, ⟨679, true, (1936/15625)⟩, ⟨569, true, (124381/1000000)⟩, ⟨179, true, (64431/500000)⟩, ⟨79, true, (78569/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (22547/200000)⟩, ⟨146, false, (285481/500000)⟩, ⟨246, true, (170043/1000000)⟩, ⟨368, true, (94669/1000000)⟩, ⟨679, true, (1936/15625)⟩, ⟨179, true, (64431/500000)⟩, ⟨79, true, (78569/500000)⟩, ⟨57, true, (25367/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨236, true, (28993/250000)⟩, ⟨237, true, (79617/500000)⟩, ⟨56, true, (123529/1000000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨156, true, (38787/250000)⟩, ⟨478, true, (115731/1000000)⟩, ⟨468, true, (89517/500000)⟩, ⟨567, true, (19511/200000)⟩, ⟨367, true, (25519/200000)⟩, ⟨169, true, (25769/200000)⟩, ⟨248, true, (100009/1000000)⟩, ⟨78, true, (140679/500000)⟩, ⟨14, true, (299501/1000000)⟩, ⟨347, true, (47159/500000)⟩, ⟨256, true, (29943/250000)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 26, 28, 36, 41, 46, 47, 50, 53, 56, 57, 59, 60, 61, 62, 63, 64, 66, 68, 69, 71, 72, 73, 74, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [29, 46, 54, 22, 73, 21, 68], ⟨17, true, (68587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [30, 47, 55, 23, 10, 3, 62], ⟨267, true, (1629/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 48, 56, 24, 57, 51, 20], ⟨167, true, (14753/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 0, 50, 51, 61, 30, 6], ⟨378, true, (47283/500000)⟩⟩, ⟨.polynomial 42, [68, 34], ⟨249, true, (193803/500000)⟩⟩, ⟨.polynomial 43, [81, 16, 28], ⟨25, true, (336301/1000000)⟩⟩, ⟨.polynomial 44, [82, 73, 4], ⟨27, true, (18141/62500)⟩⟩, ⟨.polynomial 45, [79, 74, 24], ⟨37, true, (62719/200000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (62719/200000)⟩, ⟨27, true, (18141/62500)⟩, ⟨25, true, (336301/1000000)⟩, ⟨249, true, (193803/500000)⟩, ⟨378, true, (47283/500000)⟩, ⟨167, true, (14753/125000)⟩, ⟨267, true, (1629/15625)⟩, ⟨17, true, (68587/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [78, 15, 60], ⟨45, true, (62567/200000)⟩⟩, ⟨.polynomial 47, [79, 8, 57], ⟨14, true, (161587/500000)⟩⟩, ⟨.polynomial 48, [81, 76, 25], ⟨48, true, (182517/500000)⟩⟩, ⟨.polynomial 49, [81, 17, 57], ⟨49, true, (171569/500000)⟩⟩, ⟨.polynomial 50, [22, 75, 68], ⟨235, true, (172617/500000)⟩⟩, ⟨.polynomial 51, [22, 75, 68], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 52, [37, 76, 27], ⟨125, true, (4599/12500)⟩⟩, ⟨.polynomial 53, [77, 76, 33], ⟨129, true, (62969/200000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (62969/200000)⟩, ⟨125, true, (4599/12500)⟩, ⟨123, true, (75493/250000)⟩, ⟨235, true, (172617/500000)⟩, ⟨49, true, (171569/500000)⟩, ⟨48, true, (182517/500000)⟩, ⟨14, true, (161587/500000)⟩, ⟨45, true, (62567/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [72, 70, 16], ⟨359, true, (59747/200000)⟩⟩, ⟨.polynomial 55, [69, 64, 33], ⟨456, true, (56711/200000)⟩⟩, ⟨.polynomial 56, [66, 65, 15], ⟨146, true, (38003/125000)⟩⟩, ⟨.polynomial 57, [66, 65, 23], ⟨469, true, (19369/62500)⟩⟩, ⟨.polynomial 0, [94, 88, 93, 46, 60], ⟨15, true, (112781/1000000)⟩⟩, ⟨.polynomial 1, [12, 87, 92, 90, 59], ⟨56, true, (1943/15625)⟩⟩, ⟨.polynomial 3, [8, 41, 87, 86, 53], ⟨234, true, (113217/1000000)⟩⟩, ⟨.polynomial 58, [10, 7, 9, 47, 55], ⟨239, true, (88701/500000)⟩⟩]
def state10 : List Endpoint := [⟨239, true, (88701/500000)⟩, ⟨234, true, (113217/1000000)⟩, ⟨56, true, (1943/15625)⟩, ⟨15, true, (112781/1000000)⟩, ⟨469, true, (19369/62500)⟩, ⟨146, true, (38003/125000)⟩, ⟨456, true, (56711/200000)⟩, ⟨359, true, (59747/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [88, 85, 19, 86, 54], ⟨246, true, (176553/1000000)⟩⟩, ⟨.polynomial 5, [103, 50, 99, 90, 61], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 59, [90, 73, 1, 74, 27], ⟨247, true, (70899/500000)⟩⟩, ⟨.polynomial 8, [21, 83, 101, 90, 63], ⟨57, true, (509/4000)⟩⟩, ⟨.polynomial 9, [102, 73, 7, 11, 56], ⟨59, true, (4483/40000)⟩⟩, ⟨.polynomial 60, [16, 74, 14, 12, 57], ⟨259, true, (40507/250000)⟩⟩, ⟨.polynomial 10, [16, 75, 14, 87, 62], ⟨139, true, (7957/40000)⟩⟩, ⟨.polynomial 11, [95, 76, 15, 84, 63], ⟨149, true, (124089/1000000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (124089/1000000)⟩, ⟨139, true, (7957/40000)⟩, ⟨259, true, (40507/250000)⟩, ⟨59, true, (4483/40000)⟩, ⟨57, true, (509/4000)⟩, ⟨247, true, (70899/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨246, true, (176553/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [6, 83, 101, 90, 70], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [95, 21, 94, 23, 17, 104, 76], ⟨169, true, (66121/500000)⟩⟩, ⟨.polynomial 19, [24, 97, 82, 28, 104, 19, 69], ⟨17, true, (69237/500000)⟩⟩, ⟨.polynomial 20, [109, 19, 18, 112, 6, 21, 67], ⟨39, true, (336091/1000000)⟩⟩, ⟨.polynomial 61, [107, 20, 16, 113, 24, 98, 70], ⟨69, true, (102697/1000000)⟩⟩, ⟨.polynomial 21, [111, 98, 20, 113, 8, 46, 77], ⟨256, true, (125483/1000000)⟩⟩, ⟨.polynomial 22, [21, 31, 9, 48, 2, 101, 79], ⟨279, true, (154949/1000000)⟩⟩, ⟨.polynomial 62, [6, 114, 108, 15, 13, 9, 80], ⟨289, true, (189669/1000000)⟩⟩]
def state12 : List Endpoint := [⟨289, true, (189669/1000000)⟩, ⟨279, true, (154949/1000000)⟩, ⟨256, true, (125483/1000000)⟩, ⟨69, true, (102697/1000000)⟩, ⟨39, true, (336091/1000000)⟩, ⟨17, true, (69237/500000)⟩, ⟨169, true, (66121/500000)⟩, ⟨358, true, (97791/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨289, true, (189669/1000000)⟩, ⟨279, true, (154949/1000000)⟩, ⟨256, true, (125483/1000000)⟩, ⟨69, true, (102697/1000000)⟩, ⟨17, true, (69237/500000)⟩, ⟨169, true, (66121/500000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (124089/1000000)⟩, ⟨139, true, (7957/40000)⟩, ⟨59, true, (4483/40000)⟩, ⟨57, true, (509/4000)⟩, ⟨247, true, (70899/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨234, true, (113217/1000000)⟩, ⟨56, true, (1943/15625)⟩, ⟨15, true, (112781/1000000)⟩, ⟨469, true, (19369/62500)⟩, ⟨146, true, (38003/125000)⟩, ⟨456, true, (56711/200000)⟩, ⟨359, true, (59747/200000)⟩, ⟨129, true, (62969/200000)⟩, ⟨123, true, (75493/250000)⟩, ⟨235, true, (172617/500000)⟩, ⟨49, true, (171569/500000)⟩, ⟨48, true, (182517/500000)⟩, ⟨45, true, (62567/200000)⟩, ⟨37, true, (62719/200000)⟩, ⟨378, true, (47283/500000)⟩, ⟨267, true, (1629/15625)⟩, ⟨579, true, (22547/200000)⟩, ⟨146, false, (285481/500000)⟩, ⟨179, true, (64431/500000)⟩, ⟨37, false, (1297/2000)⟩, ⟨237, true, (79617/500000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨478, true, (115731/1000000)⟩, ⟨78, true, (140679/500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 36, 38, 40, 41, 45, 48, 50, 52, 54, 60, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [72, 0, 36, 66, 71, 1, 50], ⟨678, true, (104953/1000000)⟩⟩, ⟨.polynomial 63, [26, 28, 58, 27, 25, 62, 46], ⟨347, true, (105757/1000000)⟩⟩, ⟨.polynomial 26, [71, 61, 9, 35, 22, 0, 43], ⟨137, true, (16771/125000)⟩⟩, ⟨.polynomial 27, [82, 38, 9, 78, 15, 61, 48], ⟨347, true, (56193/500000)⟩⟩, ⟨.polynomial 28, [73, 33, 11, 72, 24, 62, 45], ⟨157, true, (27167/200000)⟩⟩, ⟨.polynomial 29, [18, 10, 69, 71, 26, 21, 47], ⟨369, true, (85131/500000)⟩⟩, ⟨.polynomial 64, [86, 9, 72], ⟨29, true, (288697/1000000)⟩⟩, ⟨.polynomial 33, [84, 10, 1], ⟨39, true, (365959/1000000)⟩⟩]
def state13 : List Endpoint := [⟨39, true, (365959/1000000)⟩, ⟨29, true, (288697/1000000)⟩, ⟨369, true, (85131/500000)⟩, ⟨157, true, (27167/200000)⟩, ⟨347, true, (56193/500000)⟩, ⟨137, true, (16771/125000)⟩, ⟨347, true, (105757/1000000)⟩, ⟨678, true, (104953/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [83, 18, 66], ⟨45, true, (1253/4000)⟩⟩, ⟨.polynomial 35, [84, 13, 64], ⟨14, true, (162237/500000)⟩⟩, ⟨.polynomial 37, [82, 81, 9], ⟨78, true, (290953/1000000)⟩⟩, ⟨.polynomial 39, [22, 12, 64], ⟨249, true, (389747/1000000)⟩⟩, ⟨.polynomial 40, [79, 78, 17], ⟨129, true, (159121/500000)⟩⟩, ⟨.polynomial 65, [31, 43], ⟨145, true, (25059/200000)⟩⟩, ⟨.polynomial 66, [0], ⟨134, false, (174941/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [49, 43, 87, 95, 88, 2, 46], ⟨169, true, (135699/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (135699/1000000)⟩, ⟨134, false, (174941/200000)⟩, ⟨145, true, (25059/200000)⟩, ⟨129, true, (159121/500000)⟩, ⟨249, true, (389747/1000000)⟩, ⟨78, true, (290953/1000000)⟩, ⟨14, true, (162237/500000)⟩, ⟨45, true, (1253/4000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 82, 19, 96, 95, 38, 35], ⟨356, true, (74723/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 83, 20, 97, 43, 50, 76], ⟨367, true, (17781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 1, 32, 95, 42, 81, 75], ⟨468, true, (208957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [68, 2, 33, 96, 93, 25], ⟨568, true, (154849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 81, 30, 46, 44, 83, 77], ⟨478, true, (15233/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [53, 3, 93, 98, 36, 83, 16], ⟨156, true, (81321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [54, 4, 94, 99, 31, 41, 51], ⟨569, true, (69469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [69, 4, 94, 99, 14, 97], ⟨56, true, (124403/1000000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (124403/1000000)⟩, ⟨569, true, (69469/500000)⟩, ⟨156, true, (81321/500000)⟩, ⟨478, true, (15233/125000)⟩, ⟨568, true, (154849/500000)⟩, ⟨468, true, (208957/1000000)⟩, ⟨367, true, (17781/125000)⟩, ⟨356, true, (74723/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [70, 5, 95, 100, 73, 89, 30], ⟨356, false, (126531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 5, 96, 1, 107, 47, 95], ⟨236, true, (119763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 77, 15, 36, 108, 48, 96], ⟨237, true, (176729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [71, 88, 95, 0, 14, 35, 79], ⟨179, true, (133901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [71, 86, 96, 39, 21, 51, 37], ⟨79, true, (167023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [72, 87, 97, 40, 95, 45, 6], ⟨679, true, (5267/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [69, 14, 96, 97, 99, 18], ⟨246, true, (88451/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [70, 15, 97, 98, 73, 38], ⟨146, false, (114019/200000)⟩⟩]
def state16 : List Endpoint := [⟨146, false, (114019/200000)⟩, ⟨246, true, (88451/500000)⟩, ⟨679, true, (5267/40000)⟩, ⟨79, true, (167023/1000000)⟩, ⟨179, true, (133901/1000000)⟩, ⟨237, true, (176729/1000000)⟩, ⟨236, true, (119763/1000000)⟩, ⟨356, false, (126531/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨146, false, (114019/200000)⟩, ⟨246, true, (88451/500000)⟩, ⟨679, true, (5267/40000)⟩, ⟨79, true, (167023/1000000)⟩, ⟨179, true, (133901/1000000)⟩, ⟨237, true, (176729/1000000)⟩, ⟨236, true, (119763/1000000)⟩, ⟨356, false, (126531/200000)⟩, ⟨56, true, (124403/1000000)⟩, ⟨156, true, (81321/500000)⟩, ⟨478, true, (15233/125000)⟩, ⟨468, true, (208957/1000000)⟩, ⟨367, true, (17781/125000)⟩, ⟨356, true, (74723/200000)⟩, ⟨169, true, (135699/1000000)⟩, ⟨134, false, (174941/200000)⟩, ⟨145, true, (25059/200000)⟩, ⟨14, true, (162237/500000)⟩, ⟨39, true, (365959/1000000)⟩, ⟨157, true, (27167/200000)⟩, ⟨347, true, (56193/500000)⟩, ⟨137, true, (16771/125000)⟩, ⟨279, true, (154949/1000000)⟩, ⟨256, true, (125483/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (124089/1000000)⟩, ⟨59, true, (4483/40000)⟩, ⟨146, true, (38003/125000)⟩, ⟨359, true, (59747/200000)⟩, ⟨579, true, (22547/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 22, 24, 27, 28, 29, 33, 34, 38, 39, 41, 49, 51, 61, 64, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [34, 14, 60, 61, 62, 19, 29], ⟨567, true, (103213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 51, 22, 21, 29, 52, 48], ⟨579, true, (57437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 50, 56, 22, 74, 19, 69], ⟨17, true, (8749/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [36, 51, 57, 23, 9, 4, 63], ⟨267, true, (52727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 52, 58, 24, 59, 31, 18], ⟨167, true, (122557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 17, 61, 78, 13], ⟨57, true, (32877/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 55, 56, 69, 7], ⟨247, true, (14207/100000)⟩⟩, ⟨.polynomial 43, [81, 15, 30], ⟨25, true, (171443/500000)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (171443/500000)⟩, ⟨247, true, (14207/100000)⟩, ⟨57, true, (32877/250000)⟩, ⟨167, true, (122557/1000000)⟩, ⟨267, true, (52727/500000)⟩, ⟨17, true, (8749/62500)⟩, ⟨579, true, (57437/500000)⟩, ⟨567, true, (103213/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [82, 74, 4], ⟨27, true, (145727/500000)⟩⟩, ⟨.polynomial 45, [80, 75, 21], ⟨37, true, (41031/125000)⟩⟩, ⟨.polynomial 46, [79, 4, 63], ⟨45, true, (79377/250000)⟩⟩, ⟨.polynomial 47, [80, 8, 61], ⟨14, true, (10187/31250)⟩⟩, ⟨.polynomial 48, [82, 77, 23], ⟨48, true, (394957/1000000)⟩⟩, ⟨.polynomial 49, [82, 16, 61], ⟨49, true, (353023/1000000)⟩⟩, ⟨.polynomial 50, [19, 76, 70], ⟨235, true, (362729/1000000)⟩⟩, ⟨.polynomial 51, [21, 76, 70], ⟨123, true, (305763/1000000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (305763/1000000)⟩, ⟨235, true, (362729/1000000)⟩, ⟨49, true, (353023/1000000)⟩, ⟨48, true, (394957/1000000)⟩, ⟨14, true, (10187/31250)⟩, ⟨45, true, (79377/250000)⟩, ⟨37, true, (41031/125000)⟩, ⟨27, true, (145727/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 67, [9, 38, 64], ⟨249, true, (390019/1000000)⟩⟩, ⟨.polynomial 52, [40, 78, 26], ⟨125, true, (3049/8000)⟩⟩, ⟨.polynomial 53, [79, 78, 32], ⟨129, true, (321699/1000000)⟩⟩, ⟨.polynomial 54, [75, 73, 17], ⟨359, true, (150437/500000)⟩⟩, ⟨.polynomial 55, [73, 69, 19], ⟨456, true, (289213/1000000)⟩⟩, ⟨.polynomial 56, [71, 70, 16], ⟨146, true, (308557/1000000)⟩⟩, ⟨.polynomial 57, [71, 70, 24], ⟨469, true, (12707/40000)⟩⟩, ⟨.polynomial 0, [96, 90, 95, 49, 66], ⟨15, true, (114151/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (114151/1000000)⟩, ⟨469, true, (12707/40000)⟩, ⟨146, true, (308557/1000000)⟩, ⟨456, true, (289213/1000000)⟩, ⟨359, true, (150437/500000)⟩, ⟨129, true, (321699/1000000)⟩, ⟨125, true, (3049/8000)⟩, ⟨249, true, (390019/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [13, 89, 94, 92, 65], ⟨56, true, (124929/1000000)⟩⟩, ⟨.polynomial 4, [88, 85, 8, 86, 59], ⟨246, true, (176947/1000000)⟩⟩, ⟨.polynomial 5, [102, 50, 99, 90, 65], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 59, [90, 76, 1, 77, 27], ⟨247, true, (71039/500000)⟩⟩, ⟨.polynomial 9, [101, 75, 4, 8, 60], ⟨59, true, (112821/1000000)⟩⟩, ⟨.polynomial 68, [102, 28, 4, 85, 36], ⟨57, true, (26317/200000)⟩⟩, ⟨.polynomial 69, [5, 54, 98, 43, 74], ⟨568, true, (309763/1000000)⟩⟩, ⟨.polynomial 60, [16, 78, 13, 11, 63], ⟨259, true, (33863/200000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (33863/200000)⟩, ⟨568, true, (309763/1000000)⟩, ⟨57, true, (26317/200000)⟩, ⟨59, true, (112821/1000000)⟩, ⟨247, true, (71039/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨246, true, (176947/1000000)⟩, ⟨56, true, (124929/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [16, 57, 13, 91, 69], ⟨139, true, (203833/1000000)⟩⟩, ⟨.polynomial 11, [96, 80, 14, 49, 68], ⟨149, true, (25159/200000)⟩⟩, ⟨.polynomial 12, [7, 86, 102, 92, 75], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 71, [34, 22, 81, 105, 4, 104, 77], ⟨678, true, (28341/250000)⟩⟩, ⟨.polynomial 19, [24, 98, 86, 28, 105, 18, 74], ⟨17, true, (141521/1000000)⟩⟩, ⟨.polynomial 61, [107, 18, 14, 112, 23, 98, 74], ⟨69, true, (105297/1000000)⟩⟩, ⟨.polynomial 21, [111, 98, 18, 112, 9, 44, 81], ⟨256, true, (126333/1000000)⟩⟩, ⟨.polynomial 22, [19, 30, 10, 44, 57, 101, 83], ⟨279, true, (1293/8000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (1293/8000)⟩, ⟨256, true, (126333/1000000)⟩, ⟨69, true, (105297/1000000)⟩, ⟨17, true, (141521/1000000)⟩, ⟨678, true, (28341/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (25159/200000)⟩, ⟨139, true, (203833/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (1293/8000)⟩, ⟨256, true, (126333/1000000)⟩, ⟨69, true, (105297/1000000)⟩, ⟨17, true, (141521/1000000)⟩, ⟨678, true, (28341/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (25159/200000)⟩, ⟨139, true, (203833/1000000)⟩, ⟨259, true, (33863/200000)⟩, ⟨57, true, (26317/200000)⟩, ⟨59, true, (112821/1000000)⟩, ⟨247, true, (71039/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨56, true, (124929/1000000)⟩, ⟨15, true, (114151/1000000)⟩, ⟨469, true, (12707/40000)⟩, ⟨146, true, (308557/1000000)⟩, ⟨456, true, (289213/1000000)⟩, ⟨359, true, (150437/500000)⟩, ⟨129, true, (321699/1000000)⟩, ⟨235, true, (362729/1000000)⟩, ⟨49, true, (353023/1000000)⟩, ⟨48, true, (394957/1000000)⟩, ⟨37, true, (41031/125000)⟩, ⟨267, true, (52727/500000)⟩, ⟨579, true, (57437/500000)⟩, ⟨146, false, (114019/200000)⟩, ⟨179, true, (133901/1000000)⟩, ⟨237, true, (176729/1000000)⟩, ⟨236, true, (119763/1000000)⟩, ⟨356, false, (126531/200000)⟩, ⟨478, true, (15233/125000)⟩, ⟨356, true, (74723/200000)⟩, ⟨347, true, (56193/500000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 30, 36, 38, 40, 44, 45, 46, 47, 50, 53, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 72, [51, 29, 19, 32, 8, 59, 39], ⟨369, true, (88229/500000)⟩⟩, ⟨.polynomial 26, [68, 59, 7, 29, 20, 34, 41], ⟨137, true, (140249/1000000)⟩⟩, ⟨.polynomial 27, [79, 33, 7, 75, 14, 59, 46], ⟨347, true, (117243/1000000)⟩⟩, ⟨.polynomial 28, [70, 28, 9, 69, 22, 60, 43], ⟨157, true, (138437/1000000)⟩⟩, ⟨.polynomial 64, [82, 6, 68], ⟨29, true, (291297/1000000)⟩⟩, ⟨.polynomial 33, [80, 7, 4], ⟨39, true, (74951/200000)⟩⟩, ⟨.polynomial 34, [79, 15, 63], ⟨45, true, (63517/200000)⟩⟩, ⟨.polynomial 35, [80, 10, 61], ⟨14, true, (327521/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (327521/1000000)⟩, ⟨45, true, (63517/200000)⟩, ⟨39, true, (74951/200000)⟩, ⟨29, true, (291297/1000000)⟩, ⟨157, true, (138437/1000000)⟩, ⟨347, true, (117243/1000000)⟩, ⟨137, true, (140249/1000000)⟩, ⟨369, true, (88229/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [78, 77, 12], ⟨78, true, (74841/250000)⟩⟩, ⟨.polynomial 39, [20, 9, 61], ⟨249, true, (396703/1000000)⟩⟩, ⟨.polynomial 65, [27, 36], ⟨145, true, (128041/1000000)⟩⟩, ⟨.polynomial 66, [0], ⟨134, false, (871959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [47, 36, 82, 90, 83, 31, 39], ⟨169, true, (2142/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 77, 15, 91, 90, 33, 31], ⟨356, true, (11829/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 78, 16, 92, 37, 42, 72], ⟨367, true, (148337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 1, 28, 90, 37, 77, 71], ⟨468, true, (55851/250000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (55851/250000)⟩, ⟨367, true, (148337/1000000)⟩, ⟨356, true, (11829/31250)⟩, ⟨169, true, (2142/15625)⟩, ⟨134, false, (871959/1000000)⟩, ⟨145, true, (128041/1000000)⟩, ⟨249, true, (396703/1000000)⟩, ⟨78, true, (74841/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [64, 2, 29, 91, 88, 21], ⟨568, true, (313653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 77, 26, 40, 39, 79, 73], ⟨478, true, (125039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [52, 3, 88, 93, 32, 79, 14], ⟨156, true, (20499/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [53, 4, 89, 94, 29, 37, 44], ⟨569, true, (140083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [65, 4, 89, 94, 13, 92], ⟨56, true, (62469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 4, 90, 0, 101, 41, 89], ⟨236, true, (121619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 72, 13, 31, 102, 42, 90], ⟨237, true, (1481/8000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [66, 83, 89, 0, 42, 30, 74], ⟨179, true, (67467/500000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (67467/500000)⟩, ⟨237, true, (1481/8000)⟩, ⟨236, true, (121619/1000000)⟩, ⟨56, true, (62469/500000)⟩, ⟨569, true, (140083/1000000)⟩, ⟨156, true, (20499/125000)⟩, ⟨478, true, (125039/1000000)⟩, ⟨568, true, (313653/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [66, 81, 90, 35, 19, 45, 34], ⟨79, true, (169251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 82, 91, 36, 89, 40, 5], ⟨679, true, (132977/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 13, 90, 91, 93, 16], ⟨246, true, (89019/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 14, 91, 92, 68, 33], ⟨146, false, (71227/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [66, 15, 92, 93, 94, 24, 53], ⟨567, true, (103987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 83, 27, 26, 47, 84, 80], ⟨579, true, (115171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [67, 82, 88, 27, 8, 3, 94], ⟨267, true, (105791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 83, 89, 28, 90, 47, 18], ⟨167, true, (24703/200000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (24703/200000)⟩, ⟨267, true, (105791/1000000)⟩, ⟨579, true, (115171/1000000)⟩, ⟨567, true, (103987/1000000)⟩, ⟨146, false, (71227/125000)⟩, ⟨246, true, (89019/500000)⟩, ⟨679, true, (132977/1000000)⟩, ⟨79, true, (169251/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (24703/200000)⟩, ⟨267, true, (105791/1000000)⟩, ⟨579, true, (115171/1000000)⟩, ⟨567, true, (103987/1000000)⟩, ⟨146, false, (71227/125000)⟩, ⟨246, true, (89019/500000)⟩, ⟨679, true, (132977/1000000)⟩, ⟨79, true, (169251/1000000)⟩, ⟨179, true, (67467/500000)⟩, ⟨237, true, (1481/8000)⟩, ⟨236, true, (121619/1000000)⟩, ⟨56, true, (62469/500000)⟩, ⟨156, true, (20499/125000)⟩, ⟨478, true, (125039/1000000)⟩, ⟨468, true, (55851/250000)⟩, ⟨367, true, (148337/1000000)⟩, ⟨356, true, (11829/31250)⟩, ⟨169, true, (2142/15625)⟩, ⟨145, true, (128041/1000000)⟩, ⟨14, true, (327521/1000000)⟩, ⟨39, true, (74951/200000)⟩, ⟨347, true, (117243/1000000)⟩, ⟨279, true, (1293/8000)⟩, ⟨256, true, (126333/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (25159/200000)⟩, ⟨59, true, (112821/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 24, 26, 29, 32, 33, 37, 38, 42, 44, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [28, 3, 15, 55, 72, 11], ⟨57, true, (26487/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 1, 49, 50, 63, 6], ⟨247, true, (5693/40000)⟩⟩, ⟨.polynomial 43, [75, 13, 25], ⟨25, true, (344271/1000000)⟩⟩, ⟨.polynomial 44, [76, 68, 4], ⟨27, true, (291791/1000000)⟩⟩, ⟨.polynomial 45, [74, 69, 19], ⟨37, true, (334337/1000000)⟩⟩, ⟨.polynomial 46, [73, 4, 57], ⟨45, true, (63687/200000)⟩⟩, ⟨.polynomial 48, [75, 70, 20], ⟨48, true, (102351/250000)⟩⟩, ⟨.polynomial 49, [75, 14, 54], ⟨49, true, (355251/1000000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (355251/1000000)⟩, ⟨48, true, (102351/250000)⟩, ⟨45, true, (63687/200000)⟩, ⟨37, true, (334337/1000000)⟩, ⟨27, true, (291791/1000000)⟩, ⟨25, true, (344271/1000000)⟩, ⟨247, true, (5693/40000)⟩, ⟨57, true, (26487/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [17, 69, 63], ⟨235, true, (2969/8000)⟩⟩, ⟨.polynomial 51, [19, 69, 63], ⟨123, true, (307619/1000000)⟩⟩, ⟨.polynomial 67, [8, 32, 57], ⟨249, true, (7939/20000)⟩⟩, ⟨.polynomial 52, [34, 71, 23], ⟨125, true, (15333/40000)⟩⟩, ⟨.polynomial 53, [72, 71, 29], ⟨129, true, (20193/62500)⟩⟩, ⟨.polynomial 54, [68, 66, 15], ⟨359, true, (301171/1000000)⟩⟩, ⟨.polynomial 55, [66, 62, 17], ⟨456, true, (289987/1000000)⟩⟩, ⟨.polynomial 56, [64, 63, 15], ⟨146, true, (61903/200000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (61903/200000)⟩, ⟨456, true, (289987/1000000)⟩, ⟨359, true, (301171/1000000)⟩, ⟨129, true, (20193/62500)⟩, ⟨125, true, (15333/40000)⟩, ⟨249, true, (7939/20000)⟩, ⟨123, true, (307619/1000000)⟩, ⟨235, true, (2969/8000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [64, 63, 22], ⟨469, true, (318977/1000000)⟩⟩, ⟨.polynomial 0, [89, 83, 88, 43, 59], ⟨15, true, (114399/1000000)⟩⟩, ⟨.polynomial 1, [12, 82, 87, 85, 58], ⟨56, true, (125043/1000000)⟩⟩, ⟨.polynomial 4, [81, 78, 8, 79, 52], ⟨246, true, (89039/500000)⟩⟩, ⟨.polynomial 59, [82, 68, 0, 69, 24], ⟨247, true, (35583/250000)⟩⟩, ⟨.polynomial 9, [93, 67, 3, 7, 52], ⟨59, true, (22589/200000)⟩⟩, ⟨.polynomial 68, [94, 25, 3, 77, 50], ⟨57, true, (132451/1000000)⟩⟩, ⟨.polynomial 69, [4, 47, 90, 39, 66], ⟨568, true, (156833/500000)⟩⟩]
def state28 : List Endpoint := [⟨568, true, (156833/500000)⟩, ⟨57, true, (132451/1000000)⟩, ⟨59, true, (22589/200000)⟩, ⟨247, true, (35583/250000)⟩, ⟨246, true, (89039/500000)⟩, ⟨56, true, (125043/1000000)⟩, ⟨15, true, (114399/1000000)⟩, ⟨469, true, (318977/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [15, 70, 12, 10, 55], ⟨259, true, (171091/1000000)⟩⟩, ⟨.polynomial 70, [15, 50, 12, 83, 61], ⟨139, true, (205387/1000000)⟩⟩, ⟨.polynomial 11, [88, 72, 13, 44, 60], ⟨149, true, (127069/1000000)⟩⟩, ⟨.polynomial 71, [30, 20, 72, 96, 3, 95, 68], ⟨678, true, (116511/1000000)⟩⟩, ⟨.polynomial 19, [47, 89, 77, 25, 96, 16, 65], ⟨17, true, (142211/1000000)⟩⟩, ⟨.polynomial 61, [98, 16, 12, 103, 21, 89, 65], ⟨69, true, (105819/1000000)⟩⟩, ⟨.polynomial 21, [102, 89, 16, 103, 8, 40, 72], ⟨256, true, (126633/1000000)⟩⟩, ⟨.polynomial 22, [17, 27, 9, 40, 51, 92, 74], ⟨279, true, (4097/25000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (4097/25000)⟩, ⟨256, true, (126633/1000000)⟩, ⟨69, true, (105819/1000000)⟩, ⟨17, true, (142211/1000000)⟩, ⟨678, true, (116511/1000000)⟩, ⟨149, true, (127069/1000000)⟩, ⟨139, true, (205387/1000000)⟩, ⟨259, true, (171091/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [78, 42, 19, 48, 7, 86, 66], ⟨369, true, (17939/100000)⟩⟩, ⟨.polynomial 26, [95, 86, 6, 42, 20, 54, 68], ⟨137, true, (35923/250000)⟩⟩, ⟨.polynomial 27, [106, 47, 58, 102, 61, 86, 73], ⟨347, true, (119757/1000000)⟩⟩, ⟨.polynomial 28, [97, 37, 8, 96, 22, 87, 70], ⟨157, true, (27791/200000)⟩⟩, ⟨.polynomial 64, [109, 6, 95], ⟨29, true, (291819/1000000)⟩⟩, ⟨.polynomial 33, [107, 7, 4], ⟨39, true, (378209/1000000)⟩⟩, ⟨.polynomial 34, [106, 15, 90], ⟨45, true, (318451/1000000)⟩⟩, ⟨.polynomial 35, [107, 10, 88], ⟨14, true, (328211/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (328211/1000000)⟩, ⟨45, true, (318451/1000000)⟩, ⟨39, true, (378209/1000000)⟩, ⟨29, true, (291819/1000000)⟩, ⟨157, true, (27791/200000)⟩, ⟨347, true, (119757/1000000)⟩, ⟨137, true, (35923/250000)⟩, ⟨369, true, (17939/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨14, true, (328211/1000000)⟩, ⟨45, true, (318451/1000000)⟩, ⟨39, true, (378209/1000000)⟩, ⟨29, true, (291819/1000000)⟩, ⟨157, true, (27791/200000)⟩, ⟨347, true, (119757/1000000)⟩, ⟨137, true, (35923/250000)⟩, ⟨279, true, (4097/25000)⟩, ⟨256, true, (126633/1000000)⟩, ⟨69, true, (105819/1000000)⟩, ⟨678, true, (116511/1000000)⟩, ⟨149, true, (127069/1000000)⟩, ⟨139, true, (205387/1000000)⟩, ⟨57, true, (132451/1000000)⟩, ⟨59, true, (22589/200000)⟩, ⟨247, true, (35583/250000)⟩, ⟨56, true, (125043/1000000)⟩, ⟨15, true, (114399/1000000)⟩, ⟨469, true, (318977/1000000)⟩, ⟨146, true, (61903/200000)⟩, ⟨456, true, (289987/1000000)⟩, ⟨359, true, (301171/1000000)⟩, ⟨129, true, (20193/62500)⟩, ⟨235, true, (2969/8000)⟩, ⟨49, true, (355251/1000000)⟩, ⟨48, true, (102351/250000)⟩, ⟨37, true, (334337/1000000)⟩, ⟨267, true, (105791/1000000)⟩, ⟨579, true, (115171/1000000)⟩, ⟨146, false, (71227/125000)⟩, ⟨179, true, (67467/500000)⟩, ⟨237, true, (1481/8000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 35, 41, 42, 44, 48, 49, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [71, 70, 10], ⟨78, true, (302511/1000000)⟩⟩, ⟨.polynomial 39, [16, 8, 54], ⟨249, true, (99803/250000)⟩⟩, ⟨.polynomial 65, [22, 31], ⟨145, true, (64231/500000)⟩⟩, ⟨.polynomial 66, [0], ⟨134, false, (435769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [40, 31, 75, 83, 76, 26, 34], ⟨169, true, (34371/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 70, 14, 84, 83, 28, 26], ⟨356, true, (380379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 71, 15, 85, 32, 37, 65], ⟨367, true, (75519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 1, 23, 83, 32, 70, 64], ⟨468, true, (28789/125000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (28789/125000)⟩, ⟨367, true, (75519/500000)⟩, ⟨356, true, (380379/1000000)⟩, ⟨169, true, (34371/250000)⟩, ⟨134, false, (435769/500000)⟩, ⟨145, true, (64231/500000)⟩, ⟨249, true, (99803/250000)⟩, ⟨78, true, (302511/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [57, 2, 24, 84, 81, 40], ⟨568, true, (315131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 70, 22, 35, 34, 72, 66], ⟨478, true, (126571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [45, 3, 81, 86, 27, 72, 14], ⟨156, true, (164243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [46, 4, 82, 87, 25, 32, 39], ⟨569, true, (140257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [58, 4, 82, 87, 13, 85], ⟨56, true, (25009/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 4, 83, 0, 94, 36, 82], ⟨236, true, (12251/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [59, 65, 13, 27, 95, 37, 83], ⟨237, true, (188991/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [59, 76, 82, 0, 37, 27, 67], ⟨179, true, (67649/500000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (67649/500000)⟩, ⟨237, true, (188991/1000000)⟩, ⟨236, true, (12251/100000)⟩, ⟨56, true, (25009/200000)⟩, ⟨569, true, (140257/1000000)⟩, ⟨156, true, (164243/1000000)⟩, ⟨478, true, (126571/1000000)⟩, ⟨568, true, (315131/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [59, 74, 83, 31, 19, 40, 30], ⟨79, true, (10607/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [60, 75, 84, 32, 82, 35, 5], ⟨679, true, (26641/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 13, 83, 84, 86, 16], ⟨246, true, (178447/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 14, 84, 85, 61, 30], ⟨146, false, (71201/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [59, 15, 85, 86, 87, 24, 48], ⟨567, true, (2603/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 76, 27, 26, 42, 77, 73], ⟨579, true, (115213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [60, 75, 81, 27, 8, 3, 87], ⟨267, true, (105937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 76, 82, 28, 83, 42, 18], ⟨167, true, (61907/500000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (61907/500000)⟩, ⟨267, true, (105937/1000000)⟩, ⟨579, true, (115213/1000000)⟩, ⟨567, true, (2603/25000)⟩, ⟨146, false, (71201/125000)⟩, ⟨246, true, (178447/1000000)⟩, ⟨679, true, (26641/200000)⟩, ⟨79, true, (10607/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [58, 3, 17, 85, 102, 11], ⟨57, true, (132597/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 1, 79, 80, 93, 6], ⟨247, true, (35611/250000)⟩⟩, ⟨.polynomial 43, [105, 13, 34], ⟨25, true, (172339/500000)⟩⟩, ⟨.polynomial 44, [106, 98, 4], ⟨27, true, (291937/1000000)⟩⟩, ⟨.polynomial 45, [104, 99, 21], ⟨37, true, (168519/500000)⟩⟩, ⟨.polynomial 46, [103, 4, 87], ⟨45, true, (318597/1000000)⟩⟩, ⟨.polynomial 48, [105, 100, 22], ⟨48, true, (52039/125000)⟩⟩, ⟨.polynomial 49, [105, 14, 84], ⟨49, true, (5558/15625)⟩⟩]
def state34 : List Endpoint := [⟨49, true, (5558/15625)⟩, ⟨48, true, (52039/125000)⟩, ⟨45, true, (318597/1000000)⟩, ⟨37, true, (168519/500000)⟩, ⟨27, true, (291937/1000000)⟩, ⟨25, true, (172339/500000)⟩, ⟨247, true, (35611/250000)⟩, ⟨57, true, (132597/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨49, true, (5558/15625)⟩, ⟨48, true, (52039/125000)⟩, ⟨45, true, (318597/1000000)⟩, ⟨37, true, (168519/500000)⟩, ⟨27, true, (291937/1000000)⟩, ⟨25, true, (172339/500000)⟩, ⟨247, true, (35611/250000)⟩, ⟨167, true, (61907/500000)⟩, ⟨267, true, (105937/1000000)⟩, ⟨579, true, (115213/1000000)⟩, ⟨567, true, (2603/25000)⟩, ⟨146, false, (71201/125000)⟩, ⟨679, true, (26641/200000)⟩, ⟨179, true, (67649/500000)⟩, ⟨237, true, (188991/1000000)⟩, ⟨236, true, (12251/100000)⟩, ⟨156, true, (164243/1000000)⟩, ⟨478, true, (126571/1000000)⟩, ⟨356, true, (380379/1000000)⟩, ⟨169, true, (34371/250000)⟩, ⟨145, true, (64231/500000)⟩, ⟨14, true, (328211/1000000)⟩, ⟨39, true, (378209/1000000)⟩, ⟨347, true, (119757/1000000)⟩, ⟨279, true, (4097/25000)⟩, ⟨256, true, (126633/1000000)⟩, ⟨149, true, (127069/1000000)⟩, ⟨59, true, (22589/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 21, 22, 26, 27, 29, 32, 34, 37, 39, 40, 43, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [14, 63, 57], ⟨235, true, (374991/1000000)⟩⟩, ⟨.polynomial 51, [16, 63, 57], ⟨123, true, (30851/100000)⟩⟩, ⟨.polynomial 67, [8, 26, 51], ⟨249, true, (99831/250000)⟩⟩, ⟨.polynomial 52, [28, 65, 19], ⟨125, true, (95969/250000)⟩⟩, ⟨.polynomial 53, [66, 65, 23], ⟨129, true, (80871/250000)⟩⟩, ⟨.polynomial 54, [62, 60, 14], ⟨359, true, (301213/1000000)⟩⟩, ⟨.polynomial 55, [60, 56, 16], ⟨456, true, (7253/25000)⟩⟩, ⟨.polynomial 56, [58, 57, 14], ⟨146, true, (154907/500000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (154907/500000)⟩, ⟨456, true, (7253/25000)⟩, ⟨359, true, (301213/1000000)⟩, ⟨129, true, (80871/250000)⟩, ⟨125, true, (95969/250000)⟩, ⟨249, true, (99831/250000)⟩, ⟨123, true, (30851/100000)⟩, ⟨235, true, (374991/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [58, 57, 20], ⟨469, true, (63841/200000)⟩⟩, ⟨.polynomial 0, [83, 77, 82, 36, 53], ⟨15, true, (2861/25000)⟩⟩, ⟨.polynomial 1, [12, 76, 81, 79, 52], ⟨56, true, (125063/1000000)⟩⟩, ⟨.polynomial 4, [75, 72, 8, 73, 46], ⟨246, true, (35693/200000)⟩⟩, ⟨.polynomial 59, [76, 62, 0, 63, 23], ⟨247, true, (142447/1000000)⟩⟩, ⟨.polynomial 9, [87, 61, 3, 7, 46], ⟨59, true, (28241/250000)⟩⟩, ⟨.polynomial 68, [88, 24, 3, 71, 44], ⟨57, true, (663/5000)⟩⟩, ⟨.polynomial 69, [4, 43, 84, 33, 60], ⟨568, true, (157567/500000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (157567/500000)⟩, ⟨57, true, (663/5000)⟩, ⟨59, true, (28241/250000)⟩, ⟨247, true, (142447/1000000)⟩, ⟨246, true, (35693/200000)⟩, ⟨56, true, (125063/1000000)⟩, ⟨15, true, (2861/25000)⟩, ⟨469, true, (63841/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [15, 64, 12, 10, 49], ⟨259, true, (171709/1000000)⟩⟩, ⟨.polynomial 70, [15, 43, 12, 77, 55], ⟨139, true, (206161/1000000)⟩⟩, ⟨.polynomial 11, [82, 66, 13, 38, 54], ⟨149, true, (127293/1000000)⟩⟩, ⟨.polynomial 71, [29, 20, 66, 90, 3, 89, 62], ⟨678, true, (11783/100000)⟩⟩, ⟨.polynomial 19, [41, 83, 71, 25, 90, 16, 59], ⟨17, true, (142433/1000000)⟩⟩, ⟨.polynomial 61, [92, 16, 12, 97, 21, 83, 59], ⟨69, true, (52967/500000)⟩⟩, ⟨.polynomial 21, [96, 83, 16, 97, 8, 37, 66], ⟨256, true, (3169/25000)⟩⟩, ⟨.polynomial 22, [17, 27, 9, 37, 45, 86, 68], ⟨279, true, (164813/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (164813/1000000)⟩, ⟨256, true, (3169/25000)⟩, ⟨69, true, (52967/500000)⟩, ⟨17, true, (142433/1000000)⟩, ⟨678, true, (11783/100000)⟩, ⟨149, true, (127293/1000000)⟩, ⟨139, true, (206161/1000000)⟩, ⟨259, true, (171709/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 72, [72, 39, 19, 42, 7, 80, 60], ⟨369, true, (180457/1000000)⟩⟩, ⟨.polynomial 26, [89, 80, 6, 39, 20, 48, 62], ⟨137, true, (145281/1000000)⟩⟩, ⟨.polynomial 27, [100, 43, 54, 96, 55, 80, 67], ⟨347, true, (12097/100000)⟩⟩, ⟨.polynomial 28, [91, 36, 8, 90, 22, 81, 64], ⟨157, true, (69527/500000)⟩⟩, ⟨.polynomial 64, [103, 6, 89], ⟨29, true, (145967/500000)⟩⟩, ⟨.polynomial 33, [101, 7, 4], ⟨39, true, (379391/1000000)⟩⟩, ⟨.polynomial 34, [100, 15, 84], ⟨45, true, (1593/5000)⟩⟩, ⟨.polynomial 35, [101, 10, 82], ⟨14, true, (328433/1000000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (328433/1000000)⟩, ⟨45, true, (1593/5000)⟩, ⟨39, true, (379391/1000000)⟩, ⟨29, true, (145967/500000)⟩, ⟨157, true, (69527/500000)⟩, ⟨347, true, (12097/100000)⟩, ⟨137, true, (145281/1000000)⟩, ⟨369, true, (180457/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [99, 98, 12], ⟨78, true, (30383/100000)⟩⟩, ⟨.polynomial 39, [20, 9, 82], ⟨249, true, (20013/50000)⟩⟩, ⟨.polynomial 65, [27, 45], ⟨145, true, (6429/50000)⟩⟩, ⟨.polynomial 66, [0], ⟨134, false, (43571/50000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [68, 44, 103, 111, 104, 31, 49], ⟨169, true, (137609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [83, 98, 15, 112, 111, 36, 31], ⟨356, true, (381159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [84, 99, 16, 113, 41, 52, 93], ⟨367, true, (19031/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 1, 28, 111, 40, 98, 92], ⟨468, true, (233597/1000000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (233597/1000000)⟩, ⟨367, true, (19031/125000)⟩, ⟨356, true, (381159/1000000)⟩, ⟨169, true, (137609/1000000)⟩, ⟨134, false, (43571/50000)⟩, ⟨145, true, (6429/50000)⟩, ⟨249, true, (20013/50000)⟩, ⟨78, true, (30383/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (233597/1000000)⟩, ⟨367, true, (19031/125000)⟩, ⟨356, true, (381159/1000000)⟩, ⟨169, true, (137609/1000000)⟩, ⟨134, false, (43571/50000)⟩, ⟨145, true, (6429/50000)⟩, ⟨249, true, (20013/50000)⟩, ⟨78, true, (30383/100000)⟩, ⟨14, true, (328433/1000000)⟩, ⟨45, true, (1593/5000)⟩, ⟨39, true, (379391/1000000)⟩, ⟨29, true, (145967/500000)⟩, ⟨157, true, (69527/500000)⟩, ⟨347, true, (12097/100000)⟩, ⟨137, true, (145281/1000000)⟩, ⟨279, true, (164813/1000000)⟩, ⟨256, true, (3169/25000)⟩, ⟨149, true, (127293/1000000)⟩, ⟨139, true, (206161/1000000)⟩, ⟨57, true, (663/5000)⟩, ⟨59, true, (28241/250000)⟩, ⟨247, true, (142447/1000000)⟩, ⟨56, true, (125063/1000000)⟩, ⟨15, true, (2861/25000)⟩, ⟨469, true, (63841/200000)⟩, ⟨146, true, (154907/500000)⟩, ⟨359, true, (301213/1000000)⟩, ⟨129, true, (80871/250000)⟩, ⟨123, true, (30851/100000)⟩, ⟨235, true, (374991/1000000)⟩, ⟨49, true, (5558/15625)⟩, ⟨48, true, (52039/125000)⟩, ⟨37, true, (168519/500000)⟩, ⟨579, true, (115213/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 22, 25, 26, 27, 29, 30, 31, 32, 34, 35, 38, 39, 40, 41, 43, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [51, 2, 22, 78, 75, 34], ⟨568, true, (315751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [52, 64, 20, 33, 32, 66, 60], ⟨478, true, (15913/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [39, 3, 75, 80, 25, 66, 14], ⟨156, true, (164287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [40, 4, 76, 81, 23, 29, 36], ⟨569, true, (70141/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [52, 4, 76, 81, 13, 79], ⟨56, true, (15633/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 4, 77, 0, 88, 34, 76], ⟨236, true, (3073/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 59, 13, 25, 89, 35, 77], ⟨237, true, (763/4000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [53, 70, 76, 0, 34, 25, 61], ⟨179, true, (67721/500000)⟩⟩]
def state40 : List Endpoint := [⟨179, true, (67721/500000)⟩, ⟨237, true, (763/4000)⟩, ⟨236, true, (3073/25000)⟩, ⟨56, true, (15633/125000)⟩, ⟨569, true, (70141/500000)⟩, ⟨156, true, (164287/1000000)⟩, ⟨478, true, (15913/125000)⟩, ⟨568, true, (315751/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [53, 68, 77, 29, 19, 38, 28], ⟨79, true, (42451/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [54, 69, 78, 30, 76, 33, 5], ⟨679, true, (133249/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [51, 13, 77, 78, 80, 16], ⟨246, true, (89309/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [52, 14, 78, 79, 55, 28], ⟨146, false, (142393/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [53, 15, 79, 80, 81, 24, 45], ⟨567, true, (104143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 70, 27, 26, 39, 71, 67], ⟨579, true, (5761/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 69, 75, 27, 42, 84, 41], ⟨127, true, (354087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [55, 70, 76, 28, 9, 4, 82], ⟨267, true, (106003/1000000)⟩⟩]
def state41 : List Endpoint := [⟨267, true, (106003/1000000)⟩, ⟨127, true, (354087/1000000)⟩, ⟨579, true, (5761/50000)⟩, ⟨567, true, (104143/1000000)⟩, ⟨146, false, (142393/250000)⟩, ⟨246, true, (89309/500000)⟩, ⟨679, true, (133249/1000000)⟩, ⟨79, true, (42451/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 71, 77, 29, 78, 41, 19], ⟨167, true, (30983/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [53, 4, 18, 80, 97, 12], ⟨57, true, (1061/8000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 74, 75, 88, 7], ⟨247, true, (142481/1000000)⟩⟩, ⟨.polynomial 44, [100, 92, 3], ⟨27, true, (292003/1000000)⟩⟩, ⟨.polynomial 45, [98, 93, 21], ⟨37, true, (42281/125000)⟩⟩, ⟨.polynomial 46, [97, 3, 81], ⟨45, true, (2549/8000)⟩⟩, ⟨.polynomial 48, [99, 94, 22], ⟨48, true, (419597/1000000)⟩⟩, ⟨.polynomial 49, [99, 14, 78], ⟨49, true, (88951/250000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (88951/250000)⟩, ⟨48, true, (419597/1000000)⟩, ⟨45, true, (2549/8000)⟩, ⟨37, true, (42281/125000)⟩, ⟨27, true, (292003/1000000)⟩, ⟨247, true, (142481/1000000)⟩, ⟨57, true, (1061/8000)⟩, ⟨167, true, (30983/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [17, 93, 87], ⟨235, true, (1507/4000)⟩⟩, ⟨.polynomial 51, [19, 93, 87], ⟨123, true, (7723/25000)⟩⟩, ⟨.polynomial 67, [7, 41, 81], ⟨249, true, (200147/500000)⟩⟩, ⟨.polynomial 52, [43, 95, 24], ⟨125, true, (384047/1000000)⟩⟩, ⟨.polynomial 53, [96, 95, 31], ⟨129, true, (323609/1000000)⟩⟩, ⟨.polynomial 54, [92, 90, 15], ⟨359, true, (15061/50000)⟩⟩, ⟨.polynomial 55, [90, 86, 17], ⟨456, true, (290143/1000000)⟩⟩, ⟨.polynomial 56, [88, 87, 14], ⟨146, true, (77483/250000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (77483/250000)⟩, ⟨456, true, (290143/1000000)⟩, ⟨359, true, (15061/50000)⟩, ⟨129, true, (323609/1000000)⟩, ⟨125, true, (384047/1000000)⟩, ⟨249, true, (200147/500000)⟩, ⟨123, true, (7723/25000)⟩, ⟨235, true, (1507/4000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨146, true, (77483/250000)⟩, ⟨456, true, (290143/1000000)⟩, ⟨359, true, (15061/50000)⟩, ⟨129, true, (323609/1000000)⟩, ⟨125, true, (384047/1000000)⟩, ⟨249, true, (200147/500000)⟩, ⟨123, true, (7723/25000)⟩, ⟨235, true, (1507/4000)⟩, ⟨49, true, (88951/250000)⟩, ⟨48, true, (419597/1000000)⟩, ⟨45, true, (2549/8000)⟩, ⟨37, true, (42281/125000)⟩, ⟨27, true, (292003/1000000)⟩, ⟨57, true, (1061/8000)⟩, ⟨267, true, (106003/1000000)⟩, ⟨127, true, (354087/1000000)⟩, ⟨579, true, (5761/50000)⟩, ⟨567, true, (104143/1000000)⟩, ⟨146, false, (142393/250000)⟩, ⟨679, true, (133249/1000000)⟩, ⟨179, true, (67721/500000)⟩, ⟨237, true, (763/4000)⟩, ⟨236, true, (3073/25000)⟩, ⟨478, true, (15913/125000)⟩, ⟨356, true, (381159/1000000)⟩, ⟨145, true, (6429/50000)⟩, ⟨14, true, (328433/1000000)⟩, ⟨39, true, (379391/1000000)⟩, ⟨347, true, (12097/100000)⟩, ⟨149, true, (127293/1000000)⟩, ⟨59, true, (28241/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 30, 34, 37, 40, 42, 45, 49, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [53, 52, 19], ⟨469, true, (319249/1000000)⟩⟩, ⟨.polynomial 0, [78, 72, 77, 31, 48], ⟨15, true, (114447/1000000)⟩⟩, ⟨.polynomial 1, [12, 71, 76, 74, 47], ⟨56, true, (125067/1000000)⟩⟩, ⟨.polynomial 4, [70, 67, 8, 68, 41], ⟨246, true, (2791/15625)⟩⟩, ⟨.polynomial 59, [71, 57, 0, 58, 22], ⟨247, true, (71241/500000)⟩⟩, ⟨.polynomial 9, [82, 56, 3, 7, 41], ⟨59, true, (112967/1000000)⟩⟩, ⟨.polynomial 69, [3, 37, 78, 30, 54], ⟨568, true, (39469/125000)⟩⟩, ⟨.polynomial 60, [14, 58, 11, 9, 43], ⟨259, true, (85979/500000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (85979/500000)⟩, ⟨568, true, (39469/125000)⟩, ⟨59, true, (112967/1000000)⟩, ⟨247, true, (71241/500000)⟩, ⟨246, true, (2791/15625)⟩, ⟨56, true, (125067/1000000)⟩, ⟨15, true, (114447/1000000)⟩, ⟨469, true, (319249/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 73, [87, 62, 34, 23, 49], ⟨17, true, (35637/250000)⟩⟩, ⟨.polynomial 70, [15, 38, 12, 72, 50], ⟨139, true, (103181/500000)⟩⟩, ⟨.polynomial 11, [77, 61, 13, 35, 49], ⟨149, true, (63679/500000)⟩⟩, ⟨.polynomial 71, [28, 20, 61, 85, 4, 84, 57], ⟨678, true, (118423/1000000)⟩⟩, ⟨.polynomial 61, [86, 15, 11, 91, 20, 77, 53], ⟨69, true, (52981/500000)⟩⟩, ⟨.polynomial 21, [90, 77, 15, 91, 7, 35, 60], ⟨256, true, (126817/1000000)⟩⟩, ⟨.polynomial 22, [16, 26, 8, 35, 41, 80, 62], ⟨279, true, (165191/1000000)⟩⟩, ⟨.polynomial 72, [66, 37, 18, 39, 7, 74, 54], ⟨369, true, (18089/100000)⟩⟩]
def state45 : List Endpoint := [⟨369, true, (18089/100000)⟩, ⟨279, true, (165191/1000000)⟩, ⟨256, true, (126817/1000000)⟩, ⟨69, true, (52981/500000)⟩, ⟨678, true, (118423/1000000)⟩, ⟨149, true, (63679/500000)⟩, ⟨139, true, (103181/500000)⟩, ⟨17, true, (35637/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [83, 74, 5, 37, 19, 44, 56], ⟨137, true, (4563/31250)⟩⟩, ⟨.polynomial 27, [94, 40, 48, 90, 49, 74, 61], ⟨347, true, (2431/20000)⟩⟩, ⟨.polynomial 28, [85, 34, 7, 84, 21, 75, 58], ⟨157, true, (139079/1000000)⟩⟩, ⟨.polynomial 64, [97, 6, 83], ⟨29, true, (145981/500000)⟩⟩, ⟨.polynomial 33, [95, 7, 4], ⟨39, true, (94963/250000)⟩⟩, ⟨.polynomial 35, [94, 12, 75], ⟨14, true, (82137/250000)⟩⟩, ⟨.polynomial 37, [92, 91, 10], ⟨78, true, (304423/1000000)⟩⟩, ⟨.polynomial 39, [18, 8, 75], ⟨249, true, (400673/1000000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (400673/1000000)⟩, ⟨78, true, (304423/1000000)⟩, ⟨14, true, (82137/250000)⟩, ⟨39, true, (94963/250000)⟩, ⟨29, true, (145981/500000)⟩, ⟨157, true, (139079/1000000)⟩, ⟨347, true, (2431/20000)⟩, ⟨137, true, (4563/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [25, 42], ⟨145, true, (128601/1000000)⟩⟩, ⟨.polynomial 66, [0], ⟨134, false, (871399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [61, 40, 96, 104, 97, 29, 46], ⟨169, true, (137653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 91, 14, 105, 104, 34, 29], ⟨356, true, (381503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 92, 15, 106, 39, 49, 86], ⟨367, true, (19099/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 1, 26, 104, 38, 91, 85], ⟨468, true, (117577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [78, 2, 27, 105, 102, 61], ⟨568, true, (39503/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 91, 44, 42, 40, 93, 87], ⟨478, true, (127653/1000000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (127653/1000000)⟩, ⟨568, true, (39503/125000)⟩, ⟨468, true, (117577/500000)⟩, ⟨367, true, (19099/125000)⟩, ⟨356, true, (381503/1000000)⟩, ⟨169, true, (137653/1000000)⟩, ⟨134, false, (871399/1000000)⟩, ⟨145, true, (128601/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [66, 3, 102, 107, 30, 93, 13], ⟨156, true, (32859/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [67, 4, 103, 108, 27, 35, 49], ⟨569, true, (140287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [78, 3, 103, 31, 114, 41, 102], ⟨236, true, (123107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [79, 85, 12, 48, 115, 42, 103], ⟨237, true, (191551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [79, 96, 102, 0, 39, 26, 87], ⟨179, true, (135483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [79, 94, 103, 32, 17, 45, 31], ⟨79, true, (84911/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [80, 95, 104, 33, 102, 37, 4], ⟨679, true, (66629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [80, 93, 54, 34, 118, 17], ⟨17, true, (71297/500000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (71297/500000)⟩, ⟨679, true, (66629/500000)⟩, ⟨79, true, (84911/500000)⟩, ⟨179, true, (135483/1000000)⟩, ⟨237, true, (191551/1000000)⟩, ⟨236, true, (123107/1000000)⟩, ⟨569, true, (140287/1000000)⟩, ⟨156, true, (32859/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨17, true, (71297/500000)⟩, ⟨679, true, (66629/500000)⟩, ⟨79, true, (84911/500000)⟩, ⟨179, true, (135483/1000000)⟩, ⟨237, true, (191551/1000000)⟩, ⟨236, true, (123107/1000000)⟩, ⟨156, true, (32859/200000)⟩, ⟨478, true, (127653/1000000)⟩, ⟨568, true, (39503/125000)⟩, ⟨468, true, (117577/500000)⟩, ⟨367, true, (19099/125000)⟩, ⟨356, true, (381503/1000000)⟩, ⟨169, true, (137653/1000000)⟩, ⟨134, false, (871399/1000000)⟩, ⟨145, true, (128601/1000000)⟩, ⟨249, true, (400673/1000000)⟩, ⟨39, true, (94963/250000)⟩, ⟨157, true, (139079/1000000)⟩, ⟨347, true, (2431/20000)⟩, ⟨137, true, (4563/31250)⟩, ⟨256, true, (126817/1000000)⟩, ⟨149, true, (63679/500000)⟩, ⟨59, true, (112967/1000000)⟩, ⟨56, true, (125067/1000000)⟩, ⟨146, true, (77483/250000)⟩, ⟨359, true, (15061/50000)⟩, ⟨129, true, (323609/1000000)⟩, ⟨123, true, (7723/25000)⟩, ⟨579, true, (5761/50000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 26, 29, 34, 37, 40, 42, 43, 46, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [36, 12, 61, 62, 64, 15], ⟨246, true, (89343/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [37, 13, 62, 63, 40, 22], ⟨146, false, (569561/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [38, 14, 63, 64, 65, 19, 30], ⟨567, true, (26037/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 55, 22, 21, 28, 56, 52], ⟨579, true, (57611/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [39, 54, 60, 22, 31, 68, 30], ⟨127, true, (354419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [40, 55, 61, 23, 10, 4, 66], ⟨267, true, (6627/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 56, 62, 24, 63, 30, 18], ⟨167, true, (123983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [38, 4, 17, 65, 81, 30], ⟨57, true, (132631/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (132631/1000000)⟩, ⟨167, true, (123983/1000000)⟩, ⟨267, true, (6627/62500)⟩, ⟨127, true, (354419/1000000)⟩, ⟨579, true, (57611/500000)⟩, ⟨567, true, (26037/250000)⟩, ⟨146, false, (569561/1000000)⟩, ⟨246, true, (89343/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 59, 60, 72, 7], ⟨247, true, (28499/200000)⟩⟩, ⟨.polynomial 44, [84, 76, 3], ⟨27, true, (4563/15625)⟩⟩, ⟨.polynomial 45, [82, 77, 20], ⟨37, true, (42349/125000)⟩⟩, ⟨.polynomial 47, [81, 11, 63], ⟨14, true, (164297/500000)⟩⟩, ⟨.polynomial 48, [83, 78, 21], ⟨48, true, (210577/500000)⟩⟩, ⟨.polynomial 49, [83, 15, 63], ⟨49, true, (177911/500000)⟩⟩, ⟨.polynomial 50, [18, 77, 72], ⟨235, true, (377551/1000000)⟩⟩, ⟨.polynomial 51, [20, 77, 72], ⟨123, true, (309107/1000000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (309107/1000000)⟩, ⟨235, true, (377551/1000000)⟩, ⟨49, true, (177911/500000)⟩, ⟨48, true, (210577/500000)⟩, ⟨14, true, (164297/500000)⟩, ⟨37, true, (42349/125000)⟩, ⟨27, true, (4563/15625)⟩, ⟨247, true, (28499/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [36, 78, 22], ⟨125, true, (24007/62500)⟩⟩, ⟨.polynomial 53, [79, 78, 29], ⟨129, true, (323653/1000000)⟩⟩, ⟨.polynomial 54, [76, 74, 14], ⟨359, true, (150611/500000)⟩⟩, ⟨.polynomial 55, [74, 70, 16], ⟨456, true, (72537/250000)⟩⟩, ⟨.polynomial 56, [72, 71, 13], ⟨146, true, (309983/1000000)⟩⟩, ⟨.polynomial 57, [72, 71, 22], ⟨469, true, (159629/500000)⟩⟩, ⟨.polynomial 0, [96, 90, 95, 44, 67], ⟨15, true, (7153/62500)⟩⟩, ⟨.polynomial 9, [97, 72, 0, 4, 57], ⟨59, true, (14121/125000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (14121/125000)⟩, ⟨15, true, (7153/62500)⟩, ⟨469, true, (159629/500000)⟩, ⟨146, true, (309983/1000000)⟩, ⟨456, true, (72537/250000)⟩, ⟨359, true, (150611/500000)⟩, ⟨129, true, (323653/1000000)⟩, ⟨125, true, (24007/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [9, 73, 7, 5, 58], ⟨259, true, (86033/500000)⟩⟩, ⟨.polynomial 73, [101, 77, 13, 20, 64], ⟨17, true, (142737/1000000)⟩⟩, ⟨.polynomial 70, [10, 47, 8, 86, 65], ⟨139, true, (103217/500000)⟩⟩, ⟨.polynomial 11, [91, 76, 9, 41, 64], ⟨149, true, (127373/1000000)⟩⟩, ⟨.polynomial 71, [25, 15, 76, 99, 36, 98, 72], ⟨678, true, (118697/1000000)⟩⟩, ⟨.polynomial 61, [100, 11, 7, 105, 15, 91, 68], ⟨69, true, (10597/100000)⟩⟩, ⟨.polynomial 22, [11, 20, 6, 34, 46, 93, 76], ⟨279, true, (82677/500000)⟩⟩, ⟨.polynomial 72, [80, 36, 13, 42, 6, 88, 68], ⟨369, true, (181077/1000000)⟩⟩]
def state52 : List Endpoint := [⟨369, true, (181077/1000000)⟩, ⟨279, true, (82677/500000)⟩, ⟨69, true, (10597/100000)⟩, ⟨678, true, (118697/1000000)⟩, ⟨149, true, (127373/1000000)⟩, ⟨139, true, (103217/500000)⟩, ⟨17, true, (142737/1000000)⟩, ⟨259, true, (86033/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨369, true, (181077/1000000)⟩, ⟨279, true, (82677/500000)⟩, ⟨69, true, (10597/100000)⟩, ⟨678, true, (118697/1000000)⟩, ⟨149, true, (127373/1000000)⟩, ⟨139, true, (103217/500000)⟩, ⟨17, true, (142737/1000000)⟩, ⟨59, true, (14121/125000)⟩, ⟨469, true, (159629/500000)⟩, ⟨146, true, (309983/1000000)⟩, ⟨456, true, (72537/250000)⟩, ⟨359, true, (150611/500000)⟩, ⟨129, true, (323653/1000000)⟩, ⟨123, true, (309107/1000000)⟩, ⟨235, true, (377551/1000000)⟩, ⟨49, true, (177911/500000)⟩, ⟨48, true, (210577/500000)⟩, ⟨37, true, (42349/125000)⟩, ⟨247, true, (28499/200000)⟩, ⟨57, true, (132631/1000000)⟩, ⟨267, true, (6627/62500)⟩, ⟨127, true, (354419/1000000)⟩, ⟨579, true, (57611/500000)⟩, ⟨146, false, (569561/1000000)⟩, ⟨179, true, (135483/1000000)⟩, ⟨237, true, (191551/1000000)⟩, ⟨478, true, (127653/1000000)⟩, ⟨56, true, (125067/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨356, false, (126531/200000)⟩, ⟨37, false, (1297/2000)⟩, ⟨27, false, (568689/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 30, 35, 36, 39, 55, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [70, 26, 28, 66, 29, 51, 40], ⟨347, true, (60913/500000)⟩⟩, ⟨.polynomial 28, [61, 23, 5, 60, 13, 52, 37], ⟨157, true, (139087/1000000)⟩⟩, ⟨.polynomial 64, [73, 4, 59], ⟨29, true, (29197/100000)⟩⟩, ⟨.polynomial 33, [71, 5, 3], ⟨39, true, (380047/1000000)⟩⟩, ⟨.polynomial 35, [70, 10, 53], ⟨14, true, (328737/1000000)⟩⟩, ⟨.polynomial 37, [68, 67, 8], ⟨78, true, (304697/1000000)⟩⟩, ⟨.polynomial 39, [24, 7, 53], ⟨249, true, (400849/1000000)⟩⟩, ⟨.polynomial 65, [17, 30], ⟨145, true, (64303/500000)⟩⟩]
def state53 : List Endpoint := [⟨145, true, (64303/500000)⟩, ⟨249, true, (400849/1000000)⟩, ⟨78, true, (304697/1000000)⟩, ⟨14, true, (328737/1000000)⟩, ⟨39, true, (380047/1000000)⟩, ⟨29, true, (29197/100000)⟩, ⟨157, true, (139087/1000000)⟩, ⟨347, true, (60913/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [40, 28, 71, 79, 72, 20, 32], ⟨169, true, (137667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 66, 11, 80, 79, 23, 20], ⟨356, true, (190829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 67, 12, 81, 27, 35, 62], ⟨367, true, (76519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 1, 38, 79, 27, 66, 61], ⟨468, true, (23589/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [55, 2, 39, 80, 77, 40], ⟨568, true, (316147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 67, 32, 30, 29, 68, 63], ⟨478, true, (63909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [45, 3, 77, 82, 21, 25, 36], ⟨569, true, (2192/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [55, 2, 77, 42, 88, 29, 76], ⟨236, true, (15399/125000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (15399/125000)⟩, ⟨569, true, (2192/15625)⟩, ⟨478, true, (63909/500000)⟩, ⟨568, true, (316147/1000000)⟩, ⟨468, true, (23589/100000)⟩, ⟨367, true, (76519/500000)⟩, ⟨356, true, (190829/500000)⟩, ⟨169, true, (137667/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [56, 61, 10, 35, 89, 30, 77], ⟨237, true, (95959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 71, 76, 0, 29, 22, 63], ⟨179, true, (135497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [56, 69, 77, 36, 15, 33, 25], ⟨79, true, (84913/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [57, 70, 78, 37, 76, 27, 4], ⟨679, true, (133261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [57, 69, 41, 38, 92, 15], ⟨17, true, (28559/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [55, 12, 78, 79, 81, 14], ⟨246, true, (89357/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 13, 79, 80, 59, 26], ⟨146, false, (569559/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [57, 14, 80, 81, 82, 21, 45], ⟨567, true, (2083/20000)⟩⟩]
def state55 : List Endpoint := [⟨567, true, (2083/20000)⟩, ⟨146, false, (569559/1000000)⟩, ⟨246, true, (89357/500000)⟩, ⟨17, true, (28559/200000)⟩, ⟨679, true, (133261/1000000)⟩, ⟨79, true, (84913/500000)⟩, ⟨179, true, (135497/1000000)⟩, ⟨237, true, (95959/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 71, 76, 23, 37, 84, 36], ⟨127, true, (354569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 72, 77, 24, 9, 3, 82], ⟨267, true, (26511/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 73, 78, 25, 79, 35, 17], ⟨167, true, (24801/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [57, 3, 16, 81, 97, 54], ⟨57, true, (132633/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 1, 76, 77, 88, 6], ⟨247, true, (57/400)⟩⟩, ⟨.polynomial 44, [100, 92, 3], ⟨27, true, (73011/250000)⟩⟩, ⟨.polynomial 45, [98, 93, 19], ⟨37, true, (169519/500000)⟩⟩, ⟨.polynomial 46, [97, 3, 82], ⟨45, true, (318633/1000000)⟩⟩]
def state56 : List Endpoint := [⟨45, true, (318633/1000000)⟩, ⟨37, true, (169519/500000)⟩, ⟨27, true, (73011/250000)⟩, ⟨247, true, (57/400)⟩, ⟨57, true, (132633/1000000)⟩, ⟨167, true, (24801/200000)⟩, ⟨267, true, (26511/250000)⟩, ⟨127, true, (354569/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨45, true, (318633/1000000)⟩, ⟨37, true, (169519/500000)⟩, ⟨27, true, (73011/250000)⟩, ⟨247, true, (57/400)⟩, ⟨57, true, (132633/1000000)⟩, ⟨167, true, (24801/200000)⟩, ⟨267, true, (26511/250000)⟩, ⟨127, true, (354569/1000000)⟩, ⟨567, true, (2083/20000)⟩, ⟨17, true, (28559/200000)⟩, ⟨679, true, (133261/1000000)⟩, ⟨79, true, (84913/500000)⟩, ⟨179, true, (135497/1000000)⟩, ⟨237, true, (95959/500000)⟩, ⟨236, true, (15399/125000)⟩, ⟨478, true, (63909/500000)⟩, ⟨568, true, (316147/1000000)⟩, ⟨468, true, (23589/100000)⟩, ⟨169, true, (137667/1000000)⟩, ⟨145, true, (64303/500000)⟩, ⟨39, true, (380047/1000000)⟩, ⟨149, true, (127373/1000000)⟩, ⟨59, true, (14121/125000)⟩, ⟨359, true, (150611/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (568689/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 28, 36, 39, 43, 60, 61, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 47, [58, 9, 41], ⟨14, true, (65759/200000)⟩⟩, ⟨.polynomial 48, [60, 55, 18], ⟨48, true, (42189/100000)⟩⟩, ⟨.polynomial 49, [60, 13, 41], ⟨49, true, (177913/500000)⟩⟩, ⟨.polynomial 50, [16, 54, 49], ⟨235, true, (188959/500000)⟩⟩, ⟨.polynomial 51, [18, 54, 49], ⟨123, true, (38649/125000)⟩⟩, ⟨.polynomial 53, [55, 54, 23], ⟨129, true, (323667/1000000)⟩⟩, ⟨.polynomial 56, [47, 46, 11], ⟨146, true, (62001/200000)⟩⟩, ⟨.polynomial 57, [47, 46, 17], ⟨469, true, (319261/1000000)⟩⟩]
def state57 : List Endpoint := [⟨469, true, (319261/1000000)⟩, ⟨146, true, (62001/200000)⟩, ⟨129, true, (323667/1000000)⟩, ⟨123, true, (38649/125000)⟩, ⟨235, true, (188959/500000)⟩, ⟨49, true, (177913/500000)⟩, ⟨48, true, (42189/100000)⟩, ⟨14, true, (65759/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 1, [8, 62, 67, 65, 41], ⟨56, true, (31267/250000)⟩⟩, ⟨.polynomial 73, [73, 50, 8, 16, 39], ⟨17, true, (1143/8000)⟩⟩, ⟨.polynomial 70, [5, 31, 4, 58, 40], ⟨139, true, (206459/1000000)⟩⟩, ⟨.polynomial 11, [63, 49, 5, 30, 40], ⟨149, true, (127377/1000000)⟩⟩, ⟨.polynomial 71, [20, 10, 49, 71, 28, 70, 46], ⟨678, true, (59413/500000)⟩⟩, ⟨.polynomial 61, [72, 7, 5, 77, 10, 63, 43], ⟨69, true, (26493/250000)⟩⟩, ⟨.polynomial 22, [37, 16, 36, 27, 34, 65, 49], ⟨279, true, (82713/500000)⟩⟩, ⟨.polynomial 27, [77, 30, 39, 73, 40, 58, 47], ⟨347, true, (121957/1000000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (121957/1000000)⟩, ⟨279, true, (82713/500000)⟩, ⟨69, true, (26493/250000)⟩, ⟨678, true, (59413/500000)⟩, ⟨149, true, (127377/1000000)⟩, ⟨139, true, (206459/1000000)⟩, ⟨17, true, (1143/8000)⟩, ⟨56, true, (31267/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 35, [74, 6, 57], ⟨14, true, (2631/8000)⟩⟩, ⟨.polynomial 37, [72, 71, 4], ⟨78, true, (152413/500000)⟩⟩, ⟨.polynomial 39, [21, 3, 57], ⟨249, true, (200463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [45, 25, 74, 82, 75, 13, 31], ⟨169, true, (137671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 69, 6, 83, 82, 16, 43], ⟨356, true, (381729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 70, 7, 84, 22, 34, 65], ⟨367, true, (153149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 1, 13, 82, 20, 69, 64], ⟨468, true, (236237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [58, 2, 14, 83, 80, 47], ⟨568, true, (316203/1000000)⟩⟩]
def state59 : List Endpoint := [⟨568, true, (316203/1000000)⟩, ⟨468, true, (236237/1000000)⟩, ⟨367, true, (153149/1000000)⟩, ⟨356, true, (381729/1000000)⟩, ⟨169, true, (137671/1000000)⟩, ⟨249, true, (200463/500000)⟩, ⟨78, true, (152413/500000)⟩, ⟨14, true, (2631/8000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 70, 28, 25, 22, 71, 66], ⟨478, true, (15987/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 1, 79, 16, 90, 21, 78], ⟨236, true, (123231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 63, 8, 30, 91, 22, 79], ⟨237, true, (24011/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [58, 73, 78, 0, 21, 16, 65], ⟨179, true, (67751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [58, 69, 35, 31, 92, 11], ⟨17, true, (142907/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 9, 78, 79, 81, 10], ⟨246, true, (178727/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 10, 79, 80, 60, 18], ⟨146, false, (284779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 70, 75, 15, 26, 83, 25], ⟨127, true, (88659/250000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (88659/250000)⟩, ⟨146, false, (284779/500000)⟩, ⟨246, true, (178727/1000000)⟩, ⟨17, true, (142907/1000000)⟩, ⟨179, true, (67751/500000)⟩, ⟨237, true, (24011/125000)⟩, ⟨236, true, (123231/1000000)⟩, ⟨478, true, (15987/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨127, true, (88659/250000)⟩, ⟨146, false, (284779/500000)⟩, ⟨246, true, (178727/1000000)⟩, ⟨17, true, (142907/1000000)⟩, ⟨179, true, (67751/500000)⟩, ⟨237, true, (24011/125000)⟩, ⟨236, true, (123231/1000000)⟩, ⟨478, true, (15987/125000)⟩, ⟨568, true, (316203/1000000)⟩, ⟨468, true, (236237/1000000)⟩, ⟨367, true, (153149/1000000)⟩, ⟨169, true, (137671/1000000)⟩, ⟨347, true, (121957/1000000)⟩, ⟨69, true, (26493/250000)⟩, ⟨56, true, (31267/250000)⟩, ⟨146, true, (62001/200000)⟩, ⟨57, true, (132633/1000000)⟩, ⟨567, true, (2083/20000)⟩, ⟨359, true, (150611/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨27, false, (568689/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 18, 23, 25, 36, 40, 55, 56, 57, 58, 59, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [22, 30, 35, 12, 6, 2, 39], ⟨267, true, (2121/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [23, 31, 36, 13, 37, 16, 12], ⟨167, true, (24803/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 0, 33, 34, 44, 4], ⟨247, true, (71251/500000)⟩⟩, ⟨.polynomial 45, [53, 48, 13], ⟨37, true, (339149/1000000)⟩⟩, ⟨.polynomial 47, [52, 7, 36], ⟨14, true, (328907/1000000)⟩⟩, ⟨.polynomial 48, [54, 49, 14], ⟨48, true, (422237/1000000)⟩⟩, ⟨.polynomial 50, [11, 47, 43], ⟨235, true, (47261/125000)⟩⟩, ⟨.polynomial 51, [13, 47, 43], ⟨123, true, (309231/1000000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (309231/1000000)⟩, ⟨235, true, (47261/125000)⟩, ⟨48, true, (422237/1000000)⟩, ⟨14, true, (328907/1000000)⟩, ⟨37, true, (339149/1000000)⟩, ⟨247, true, (71251/500000)⟩, ⟨167, true, (24803/200000)⟩, ⟨267, true, (2121/20000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [48, 47, 19], ⟨129, true, (323671/1000000)⟩⟩, ⟨.polynomial 56, [41, 40, 7], ⟨146, true, (62003/200000)⟩⟩, ⟨.polynomial 73, [64, 42, 5, 10, 33], ⟨17, true, (28589/200000)⟩⟩, ⟨.polynomial 71, [28, 5, 39, 60, 19, 59, 36], ⟨678, true, (59443/500000)⟩⟩, ⟨.polynomial 27, [64, 19, 31, 60, 32, 46, 36], ⟨347, true, (122019/1000000)⟩⟩, ⟨.polynomial 35, [61, 2, 45], ⟨14, true, (65789/200000)⟩⟩, ⟨.polynomial 37, [59, 58, 2], ⟨78, true, (152443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [36, 14, 60, 68, 61, 6, 19], ⟨169, true, (137673/1000000)⟩⟩]
def state62 : List Endpoint := [⟨169, true, (137673/1000000)⟩, ⟨78, true, (152443/500000)⟩, ⟨14, true, (65789/200000)⟩, ⟨347, true, (122019/1000000)⟩, ⟨678, true, (59443/500000)⟩, ⟨17, true, (28589/200000)⟩, ⟨146, true, (62003/200000)⟩, ⟨129, true, (323671/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [43, 55, 29, 69, 68, 9, 34], ⟨356, true, (381761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [44, 56, 30, 70, 13, 22, 52], ⟨367, true, (383/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 1, 32, 68, 12, 56, 51], ⟨468, true, (591/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [45, 2, 33, 69, 66, 38], ⟨568, true, (79057/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [46, 57, 36, 16, 14, 58, 53], ⟨478, true, (127933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 1, 65, 35, 76, 14, 64], ⟨236, true, (123249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 50, 7, 38, 77, 15, 65], ⟨237, true, (192167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [46, 55, 23, 20, 77, 9], ⟨17, true, (142961/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (142961/1000000)⟩, ⟨237, true, (192167/1000000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨478, true, (127933/1000000)⟩, ⟨568, true, (79057/250000)⟩, ⟨468, true, (591/2500)⟩, ⟨367, true, (383/2500)⟩, ⟨356, true, (381761/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨17, true, (142961/1000000)⟩, ⟨237, true, (192167/1000000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨478, true, (127933/1000000)⟩, ⟨568, true, (79057/250000)⟩, ⟨468, true, (591/2500)⟩, ⟨367, true, (383/2500)⟩, ⟨169, true, (137673/1000000)⟩, ⟨347, true, (122019/1000000)⟩, ⟨146, true, (62003/200000)⟩, ⟨129, true, (323671/1000000)⟩, ⟨123, true, (309231/1000000)⟩, ⟨57, true, (132633/1000000)⟩, ⟨567, true, (2083/20000)⟩, ⟨359, true, (150611/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 8, 11, 14, 15, 16, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [17, 24, 29, 8, 11, 36, 10], ⟨127, true, (354667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [18, 25, 30, 9, 31, 10, 8], ⟨167, true, (6201/50000)⟩⟩, ⟨.polynomial 45, [45, 41, 8], ⟨37, true, (212/625)⟩⟩, ⟨.polynomial 47, [44, 3, 29], ⟨14, true, (328961/1000000)⟩⟩, ⟨.polynomial 48, [46, 42, 9], ⟨48, true, (264/625)⟩⟩, ⟨.polynomial 50, [6, 40, 36], ⟨235, true, (378167/1000000)⟩⟩, ⟨.polynomial 51, [8, 40, 36], ⟨123, true, (309249/1000000)⟩⟩, ⟨.polynomial 53, [41, 40, 14], ⟨129, true, (323673/1000000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (323673/1000000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨235, true, (378167/1000000)⟩, ⟨48, true, (264/625)⟩, ⟨14, true, (328961/1000000)⟩, ⟨37, true, (212/625)⟩, ⟨167, true, (6201/50000)⟩, ⟨127, true, (354667/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 56, [34, 33, 6], ⟨146, true, (15501/50000)⟩⟩, ⟨.polynomial 73, [55, 35, 5, 8, 27], ⟨17, true, (142979/1000000)⟩⟩, ⟨.polynomial 71, [23, 5, 32, 52, 14, 51, 30], ⟨678, true, (59457/500000)⟩⟩, ⟨.polynomial 27, [56, 14, 26, 52, 27, 39, 30], ⟨347, true, (1907/15625)⟩⟩, ⟨.polynomial 35, [53, 2, 38], ⟨14, true, (328979/1000000)⟩⟩, ⟨.polynomial 37, [52, 51, 2], ⟨78, true, (152457/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [35, 45, 26, 11, 9, 46, 41], ⟨478, true, (2559/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [32, 39, 44, 3, 8, 51, 7], ⟨127, true, (354681/1000000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (354681/1000000)⟩, ⟨478, true, (2559/20000)⟩, ⟨78, true, (152457/500000)⟩, ⟨14, true, (328979/1000000)⟩, ⟨347, true, (1907/15625)⟩, ⟨678, true, (59457/500000)⟩, ⟨17, true, (142979/1000000)⟩, ⟨146, true, (15501/50000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-264/625),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-328979/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-378167/1000000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-323673/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-150611/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-2559/20000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-354681/1000000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-15501/50000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-152457/500000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6]), (-1,[1])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation36
def factor36 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor37 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (264/625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((264/625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨14, true, (328979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((328979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (378167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((378167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (323673/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((323673/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (150611/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((150611/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (2559/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((2559/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (354681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((354681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (15501/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((15501/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (152457/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((152457/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation36.terms (by simpa [CoordinateRelation36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124631/1000000),(66059/125000)), ((128013/1000000),(413347/1000000)), ((4371/8000),(872039/1000000)), ((4371/8000),(851119/1000000)), ((4371/8000),(872039/1000000)), ((22909/40000),(851119/1000000)), ((38527/250000),(413347/1000000)), ((43517/200000),(54389/100000)), ((53717/125000),(780237/1000000)), ((449293/1000000),(11924/15625)), ((719787/1000000),1), ((124631/1000000),(435051/1000000)), ((123691/500000),(572057/1000000)), ((400129/500000),1)]

def box0 : Box := [((31/251),(136879/250000)), ((31/251),(62291/125000)), ((529671/1000000),(220/251)), ((67587/125000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(217157/250000)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((708457/1000000),1), ((31/251),(90819/200000)), ((33717/200000),(575273/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(67587/125000)⟩, ⟨0,11,false,(90819/200000)⟩, ⟨1,10,true,(708457/1000000)⟩, ⟨2,0,false,(136879/250000)⟩, ⟨3,1,false,(62291/125000)⟩, ⟨4,12,true,(33717/200000)⟩, ⟨5,12,false,(575273/1000000)⟩, ⟨6,5,false,(217157/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(136879/250000)), ((31/251),(62291/125000)), ((529671/1000000),(220/251)), ((67587/125000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(217157/250000)), ((15977/125000),(44999/100000)), ((43301/200000),(580439/1000000)), ((420581/1000000),(156699/200000)), ((419561/1000000),(782417/1000000)), ((708457/1000000),1), ((31/251),(90819/200000)), ((33717/200000),(575273/1000000)), ((363119/500000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(363119/500000)⟩, ⟨7,6,false,(137741/250000)⟩, ⟨8,8,false,(43149/50000)⟩, ⟨9,9,false,(782417/1000000)⟩, ⟨10,6,true,(15977/125000)⟩, ⟨11,6,false,(44999/100000)⟩, ⟨12,8,false,(156699/200000)⟩, ⟨13,8,true,(420581/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(136879/250000)), ((31/251),(62291/125000)), ((529671/1000000),(875189/1000000)), ((67587/125000),(173677/200000)), ((23343/55000),(875189/1000000)), ((67587/125000),(173677/200000)), ((15977/125000),(44999/100000)), ((43301/200000),(140537/250000)), ((420581/1000000),(156699/200000)), ((428419/1000000),(782417/1000000)), ((708457/1000000),1), ((31/251),(90819/200000)), ((33717/200000),(575273/1000000)), ((363119/500000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(140537/250000)⟩, ⟨15,9,true,(428419/1000000)⟩, ⟨16,3,false,(217157/250000)⟩, ⟨16,5,true,(67587/125000)⟩, ⟨17,2,false,(875189/1000000)⟩, ⟨18,4,false,(875189/1000000)⟩, ⟨19,3,false,(173677/200000)⟩, ⟨20,5,false,(173677/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15493/125000),(136879/250000)), ((4997/40000),(44999/100000)), ((66851/125000),(875189/1000000)), ((545243/1000000),(173677/200000)), ((67587/125000),(875189/1000000)), ((67587/125000),(173677/200000)), ((15977/125000),(44999/100000)), ((43301/200000),(278049/500000)), ((420581/1000000),(156699/200000)), ((428419/1000000),(782417/1000000)), ((708457/1000000),1), ((31/251),(90819/200000)), ((33717/200000),(575273/1000000)), ((363119/500000),1)]
def cutGroup3 : List Cut := [⟨21,1,true,(31213/250000)⟩, ⟨22,1,false,(44999/100000)⟩, ⟨23,4,true,(67587/125000)⟩, ⟨24,2,true,(66851/125000)⟩, ⟨25,7,false,(278049/500000)⟩, ⟨26,0,true,(15493/125000)⟩, ⟨27,1,true,(4997/40000)⟩, ⟨0,3,true,(545243/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15493/125000),(269703/500000)), ((4997/40000),(44999/100000)), ((66851/125000),(875073/1000000)), ((545243/1000000),(173677/200000)), ((67587/125000),(875189/1000000)), ((551327/1000000),(173677/200000)), ((15977/125000),(44999/100000)), ((43301/200000),(278049/500000)), ((420581/1000000),(156699/200000)), ((428419/1000000),(782417/1000000)), ((17841/25000),1), ((30989/250000),(89197/200000)), ((1767/8000),(573967/1000000)), ((363119/500000),1)]
def cutGroup4 : List Cut := [⟨0,11,false,(89197/200000)⟩, ⟨1,10,true,(17841/25000)⟩, ⟨2,0,false,(269703/500000)⟩, ⟨28,11,true,(30989/250000)⟩, ⟨29,5,true,(551327/1000000)⟩, ⟨4,12,true,(1767/8000)⟩, ⟨30,2,false,(875073/1000000)⟩, ⟨5,12,false,(573967/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15493/125000),(269703/500000)), ((4997/40000),(44999/100000)), ((66851/125000),(875073/1000000)), ((545243/1000000),(173677/200000)), ((67587/125000),(875189/1000000)), ((551327/1000000),(857867/1000000)), ((4761/31250),(212967/500000)), ((43389/200000),(278049/500000)), ((106447/250000),(782163/1000000)), ((428419/1000000),(193277/250000)), ((17841/25000),1), ((30989/250000),(89197/200000)), ((1767/8000),(573967/1000000)), ((770823/1000000),1)]
def cutGroup5 : List Cut := [⟨6,5,false,(857867/1000000)⟩, ⟨6,13,true,(770823/1000000)⟩, ⟨9,9,false,(193277/250000)⟩, ⟨31,7,true,(43389/200000)⟩, ⟨10,6,true,(4761/31250)⟩, ⟨11,6,false,(212967/500000)⟩, ⟨12,8,false,(782163/1000000)⟩, ⟨13,8,true,(106447/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4959/40000),(269703/500000)), ((4997/40000),(44999/100000)), ((67587/125000),(873279/1000000)), ((545243/1000000),(857867/1000000)), ((67587/125000),(875073/1000000)), ((551327/1000000),(857867/1000000)), ((4761/31250),(212967/500000)), ((43389/200000),(552327/1000000)), ((106447/250000),(782163/1000000)), ((428863/1000000),(193277/250000)), ((17841/25000),1), ((4959/40000),(89197/200000)), ((1767/8000),(573967/1000000)), ((770823/1000000),1)]
def cutGroup6 : List Cut := [⟨14,7,false,(552327/1000000)⟩, ⟨15,9,true,(428863/1000000)⟩, ⟨16,3,false,(857867/1000000)⟩, ⟨32,2,true,(67587/125000)⟩, ⟨32,4,false,(875073/1000000)⟩, ⟨33,0,true,(4959/40000)⟩, ⟨34,11,true,(4959/40000)⟩, ⟨17,2,false,(873279/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4959/40000),(269703/500000)), ((126793/1000000),(212967/500000)), ((541977/1000000),(873279/1000000)), ((545243/1000000),(857451/1000000)), ((545243/1000000),(873279/1000000)), ((551327/1000000),(857451/1000000)), ((4761/31250),(212967/500000)), ((43389/200000),(552327/1000000)), ((106447/250000),(782163/1000000)), ((112223/250000),(193277/250000)), ((17841/25000),1), ((4959/40000),(89197/200000)), ((1767/8000),(573967/1000000)), ((770823/1000000),1)]
def cutGroup7 : List Cut := [⟨18,4,false,(873279/1000000)⟩, ⟨19,3,false,(857451/1000000)⟩, ⟨20,5,false,(857451/1000000)⟩, ⟨21,1,true,(126793/1000000)⟩, ⟨22,1,false,(212967/500000)⟩, ⟨23,4,true,(545243/1000000)⟩, ⟨24,2,true,(541977/1000000)⟩, ⟨35,9,true,(112223/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124583/1000000),(268983/500000)), ((63449/500000),(212967/500000)), ((545243/1000000),(873279/1000000)), ((4371/8000),(857451/1000000)), ((545243/1000000),(873279/1000000)), ((551327/1000000),(857451/1000000)), ((4761/31250),(212967/500000)), ((43389/200000),(17197/31250)), ((106447/250000),(782163/1000000)), ((112223/250000),(193277/250000)), ((719579/1000000),1), ((4959/40000),(435051/1000000)), ((1767/8000),(573967/1000000)), ((770823/1000000),1)]
def cutGroup8 : List Cut := [⟨25,7,false,(17197/31250)⟩, ⟨36,2,true,(545243/1000000)⟩, ⟨26,0,true,(124583/1000000)⟩, ⟨27,1,true,(63449/500000)⟩, ⟨37,0,false,(268983/500000)⟩, ⟨0,3,true,(4371/8000)⟩, ⟨0,11,false,(435051/1000000)⟩, ⟨1,10,true,(719579/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124583/1000000),(66059/125000)), ((63449/500000),(212967/500000)), ((545243/1000000),(873099/1000000)), ((4371/8000),(857451/1000000)), ((545243/1000000),(873279/1000000)), ((22909/40000),(425707/500000)), ((4761/31250),(212967/500000)), ((43389/200000),(17197/31250)), ((106447/250000),(782163/1000000)), ((112223/250000),(193277/250000)), ((719787/1000000),1), ((124601/1000000),(435051/1000000)), ((123691/500000),(572057/1000000)), ((770823/1000000),1)]
def cutGroup9 : List Cut := [⟨2,0,false,(66059/125000)⟩, ⟨28,11,true,(124601/1000000)⟩, ⟨29,5,true,(22909/40000)⟩, ⟨4,12,true,(123691/500000)⟩, ⟨30,2,false,(873099/1000000)⟩, ⟨30,10,true,(719787/1000000)⟩, ⟨5,12,false,(572057/1000000)⟩, ⟨6,5,false,(425707/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124583/1000000),(66059/125000)), ((63449/500000),(212967/500000)), ((545243/1000000),(873099/1000000)), ((4371/8000),(857451/1000000)), ((545243/1000000),(873279/1000000)), ((22909/40000),(425707/500000)), ((38527/250000),(413347/1000000)), ((43517/200000),(54389/100000)), ((53717/125000),(780237/1000000)), ((112223/250000),(11924/15625)), ((719787/1000000),1), ((124601/1000000),(435051/1000000)), ((123691/500000),(572057/1000000)), ((400129/500000),1)]
def cutGroup10 : List Cut := [⟨6,13,true,(400129/500000)⟩, ⟨9,9,false,(11924/15625)⟩, ⟨31,7,true,(43517/200000)⟩, ⟨10,6,true,(38527/250000)⟩, ⟨11,6,false,(413347/1000000)⟩, ⟨12,8,false,(780237/1000000)⟩, ⟨13,8,true,(53717/125000)⟩, ⟨14,7,false,(54389/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((124631/1000000),(66059/125000)), ((63449/500000),(212967/500000)), ((545243/1000000),(872039/1000000)), ((4371/8000),(851119/1000000)), ((545243/1000000),(872039/1000000)), ((22909/40000),(851119/1000000)), ((38527/250000),(413347/1000000)), ((43517/200000),(54389/100000)), ((53717/125000),(780237/1000000)), ((112223/250000),(11924/15625)), ((719787/1000000),1), ((124631/1000000),(435051/1000000)), ((123691/500000),(572057/1000000)), ((400129/500000),1)]
def cutGroup11 : List Cut := [⟨16,3,false,(425707/500000)⟩, ⟨32,4,false,(873099/1000000)⟩, ⟨33,0,true,(124631/1000000)⟩, ⟨34,11,true,(124631/1000000)⟩, ⟨17,2,false,(872039/1000000)⟩, ⟨18,4,false,(872039/1000000)⟩, ⟨19,3,false,(851119/1000000)⟩, ⟨20,5,false,(851119/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨21,1,true,(128013/1000000)⟩, ⟨22,1,false,(413347/1000000)⟩, ⟨23,4,true,(4371/8000)⟩, ⟨24,2,true,(109257/200000)⟩, ⟨35,9,true,(449293/1000000)⟩, ⟨36,2,true,(4371/8000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-158056267411/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4879079143/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((74920010313/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12193768981/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1156575939/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2193451447/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-33257/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((28081290773/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-358866131/20000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17690717387/200000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8750833633/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-1795817997/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨589, false, (114472911899/200000000000)⟩, ⟨148, false, (90811/125000)⟩, ⟨146, false, (316767/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (1247579693/2000000000)⟩, ⟨359, false, (624657/1000000)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨128, false, (199464221779/250000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨123, false, (316627332547/500000000000)⟩, ⟨235, false, (372013/500000)⟩, ⟨234, false, (316627332547/500000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨14, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨39, false, (417325971679/500000000000)⟩, ⟨37, false, (327021489621/500000000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨27, false, (31833191767/62500000000)⟩, ⟨25, false, (20492277457/31250000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (1371081353/8000000000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨345, true, (127961/1000000)⟩, ⟨289, true, (17618411731/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (7352387529/20000000000)⟩, ⟨249, true, (31988028741/100000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (114472911899/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((114472911899/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (90811/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((90811/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (316767/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((316767/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (1247579693/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1247579693/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (624657/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((624657/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872039/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872039/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (708103623167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((708103623167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (851119/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((851119/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (54842809649/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54842809649/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (199464221779/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((199464221779/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (200937119087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((200937119087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (6454134101/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((6454134101/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (851119/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((851119/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (2573617849/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2573617849/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (316627332547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((316627332547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (372013/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((372013/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (316627332547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((316627332547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875369/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875369/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (90811/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((90811/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (90811/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((90811/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (322469311/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((322469311/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (417325971679/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((417325971679/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (327021489621/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((327021489621/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872039/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872039/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6215259889/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6215259889/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (31833191767/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((31833191767/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (20492277457/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((20492277457/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (661837169509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((661837169509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (148881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-148881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4371/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4371/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (1371081353/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-1371081353/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (10994935447/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-10994935447/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (127961/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127961/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (17618411731/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-17618411731/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (7352387529/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-7352387529/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (31988028741/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-31988028741/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (8,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 5 0 2 8 9
def clause : Clause := [[(-1,[28, 359]), (1,[289, 35]), (-1,[89, 235]), (-1,[29, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 75, 49], ⟨34, true, (71477/200000)⟩⟩, ⟨.polynomial 1, [81, 70, 80, 71, 23], ⟨15, true, (21683/200000)⟩⟩, ⟨.polynomial 2, [79, 69, 77, 73, 21], ⟨56, true, (31139/250000)⟩⟩, ⟨.polynomial 3, [63, 56, 62, 59, 12], ⟨246, true, (171929/1000000)⟩⟩, ⟨.polynomial 4, [91, 49, 84, 65, 20], ⟨38, true, (98371/1000000)⟩⟩, ⟨.polynomial 5, [68, 53, 66, 55, 9], ⟨234, true, (30889/250000)⟩⟩, ⟨.polynomial 5, [69, 54, 67, 56, 23], ⟨138, true, (12171/100000)⟩⟩, ⟨.polynomial 6, [6, 43, 81, 57, 27], ⟨347, true, (29031/250000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (29031/250000)⟩, ⟨138, true, (12171/100000)⟩, ⟨234, true, (30889/250000)⟩, ⟨38, true, (98371/1000000)⟩, ⟨246, true, (171929/1000000)⟩, ⟨56, true, (31139/250000)⟩, ⟨15, true, (21683/200000)⟩, ⟨34, true, (71477/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [68, 43, 4, 44, 10], ⟨247, true, (63557/500000)⟩⟩, ⟨.polynomial 8, [94, 55, 89, 66, 25], ⟨57, true, (6081/50000)⟩⟩, ⟨.polynomial 9, [90, 42, 8, 54, 16], ⟨59, true, (108699/1000000)⟩⟩, ⟨.polynomial 10, [75, 43, 69, 55, 17], ⟨259, true, (14737/100000)⟩⟩, ⟨.polynomial 11, [75, 44, 67, 59, 23], ⟨139, true, (110971/500000)⟩⟩, ⟨.polynomial 12, [73, 45, 68, 54, 24], ⟨149, true, (131981/1000000)⟩⟩, ⟨.polynomial 13, [9, 53, 85, 62, 33], ⟨358, true, (101433/1000000)⟩⟩, ⟨.polynomial 14, [46, 102, 68, 95, 3, 93, 37], ⟨256, true, (10411/100000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (10411/100000)⟩, ⟨358, true, (101433/1000000)⟩, ⟨149, true, (131981/1000000)⟩, ⟨139, true, (110971/500000)⟩, ⟨259, true, (14737/100000)⟩, ⟨59, true, (108699/1000000)⟩, ⟨57, true, (6081/50000)⟩, ⟨247, true, (63557/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [80, 90, 62, 102, 73, 15, 37], ⟨237, true, (65999/500000)⟩⟩, ⟨.polynomial 16, [73, 89, 70, 93, 72, 92, 45], ⟨169, true, (117613/1000000)⟩⟩, ⟨.polynomial 17, [94, 75, 54, 103, 92, 76, 32], ⟨17, true, (4181/31250)⟩⟩, ⟨.polynomial 18, [56, 76, 54, 77, 55, 3, 33], ⟨167, true, (108513/1000000)⟩⟩, ⟨.polynomial 19, [100, 75, 64, 104, 9, 83, 31], ⟨39, true, (155459/500000)⟩⟩, ⟨.polynomial 20, [68, 74, 53, 83, 65, 77, 24], ⟨256, true, (6189/50000)⟩⟩, ⟨.polynomial 21, [66, 104, 11, 5, 1, 79, 46], ⟨279, true, (1111/8000)⟩⟩, ⟨.polynomial 22, [98, 75, 90, 82, 96, 76, 48], ⟨468, true, (144967/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (144967/1000000)⟩, ⟨279, true, (1111/8000)⟩, ⟨256, true, (6189/50000)⟩, ⟨39, true, (155459/500000)⟩, ⟨167, true, (108513/1000000)⟩, ⟨17, true, (4181/31250)⟩, ⟨169, true, (117613/1000000)⟩, ⟨237, true, (65999/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [92, 76, 89, 77, 91, 1, 49], ⟨678, true, (13889/125000)⟩⟩, ⟨.polynomial 24, [85, 67, 11, 8, 80, 17, 37], ⟨137, true, (141753/1000000)⟩⟩, ⟨.polynomial 25, [108, 12, 3, 102, 107, 62, 39], ⟨79, true, (119273/1000000)⟩⟩, ⟨.polynomial 26, [87, 56, 13, 84, 82, 67, 39], ⟨157, true, (7961/62500)⟩⟩, ⟨.polynomial 27, [22, 8, 78, 82, 91, 63, 41], ⟨367, true, (26577/250000)⟩⟩, ⟨.polynomial 28, [112, 104, 25], ⟨24, true, (357929/1000000)⟩⟩, ⟨.polynomial 29, [108, 98, 1], ⟨37, true, (73077/250000)⟩⟩, ⟨.polynomial 30, [105, 21, 71], ⟨45, true, (15381/50000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (15381/50000)⟩, ⟨37, true, (73077/250000)⟩, ⟨24, true, (357929/1000000)⟩, ⟨367, true, (26577/250000)⟩, ⟨157, true, (7961/62500)⟩, ⟨79, true, (119273/1000000)⟩, ⟨137, true, (141753/1000000)⟩, ⟨678, true, (13889/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [106, 13, 68], ⟨14, true, (19987/62500)⟩⟩, ⟨.polynomial 32, [108, 100, 9], ⟨48, true, (330967/1000000)⟩⟩, ⟨.polynomial 33, [108, 7, 67], ⟨49, true, (305273/1000000)⟩⟩, ⟨.polynomial 34, [103, 102, 10], ⟨78, true, (37139/125000)⟩⟩, ⟨.polynomial 35, [19, 93, 82], ⟨235, true, (158999/500000)⟩⟩, ⟨.polynomial 36, [50, 28, 73], ⟨127, false, (126201/200000)⟩⟩, ⟨.polynomial 37, [29, 15, 71], ⟨249, true, (358989/1000000)⟩⟩, ⟨.polynomial 38, [95, 93, 19], ⟨127, true, (294513/1000000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (294513/1000000)⟩, ⟨249, true, (358989/1000000)⟩, ⟨127, false, (126201/200000)⟩, ⟨235, true, (158999/500000)⟩, ⟨78, true, (37139/125000)⟩, ⟨49, true, (305273/1000000)⟩, ⟨48, true, (330967/1000000)⟩, ⟨14, true, (19987/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨127, true, (294513/1000000)⟩, ⟨249, true, (358989/1000000)⟩, ⟨127, false, (126201/200000)⟩, ⟨235, true, (158999/500000)⟩, ⟨78, true, (37139/125000)⟩, ⟨49, true, (305273/1000000)⟩, ⟨48, true, (330967/1000000)⟩, ⟨14, true, (19987/62500)⟩, ⟨45, true, (15381/50000)⟩, ⟨37, true, (73077/250000)⟩, ⟨24, true, (357929/1000000)⟩, ⟨157, true, (7961/62500)⟩, ⟨137, true, (141753/1000000)⟩, ⟨256, true, (6189/50000)⟩, ⟨167, true, (108513/1000000)⟩, ⟨17, true, (4181/31250)⟩, ⟨169, true, (117613/1000000)⟩, ⟨237, true, (65999/500000)⟩, ⟨358, true, (101433/1000000)⟩, ⟨149, true, (131981/1000000)⟩, ⟨139, true, (110971/500000)⟩, ⟨259, true, (14737/100000)⟩, ⟨59, true, (108699/1000000)⟩, ⟨57, true, (6081/50000)⟩, ⟨347, true, (29031/250000)⟩, ⟨138, true, (12171/100000)⟩, ⟨234, true, (30889/250000)⟩, ⟨246, true, (171929/1000000)⟩, ⟨56, true, (31139/250000)⟩, ⟨589, false, (114472911899/200000000000)⟩, ⟨148, false, (90811/125000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (624657/1000000)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨128, false, (199464221779/250000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨123, false, (316627332547/500000000000)⟩, ⟨235, false, (372013/500000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨14, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨37, false, (327021489621/500000000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨27, false, (31833191767/62500000000)⟩, ⟨25, false, (20492277457/31250000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨345, true, (127961/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 93, 94, 96, 97, 100, 101, 106, 107, 108, 109, 111, 114, 115, 118, 119, 120, 121, 123, 124, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [74, 72, 16], ⟨129, true, (303613/1000000)⟩⟩, ⟨.polynomial 40, [25, 65, 57], ⟨349, true, (75531/250000)⟩⟩, ⟨.polynomial 41, [61, 60, 16], ⟨146, true, (294513/1000000)⟩⟩, ⟨.polynomial 42, [7, 54], ⟨278, true, (29837/200000)⟩⟩, ⟨.polynomial 43, [11, 51], ⟨15, true, (59091/500000)⟩⟩, ⟨.polynomial 44, [4, 7], ⟨179, true, (58169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [57, 79, 86, 95, 87, 5, 0], ⟨169, true, (135717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 79, 85, 96, 94, 10, 73], ⟨356, true, (72783/200000)⟩⟩]
def state5 : List Endpoint := [⟨356, true, (72783/200000)⟩, ⟨169, true, (135717/1000000)⟩, ⟨179, true, (58169/500000)⟩, ⟨15, true, (59091/500000)⟩, ⟨278, true, (29837/200000)⟩, ⟨146, true, (294513/1000000)⟩, ⟨349, true, (75531/250000)⟩, ⟨129, true, (303613/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 80, 86, 97, 17, 25, 72], ⟨367, true, (34393/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 1, 37, 94, 15, 78, 70], ⟨468, true, (192307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [59, 2, 38, 95, 92, 28], ⟨568, true, (38013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [59, 2, 91, 96, 6, 79, 22], ⟨156, true, (1443/8000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [58, 71, 27, 95, 22, 88], ⟨247, true, (6733/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [58, 3, 92, 97, 21, 95], ⟨56, true, (6411/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [59, 4, 93, 98, 63, 85, 32], ⟨356, false, (619409/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 4, 94, 1, 106, 18, 92], ⟨236, true, (116903/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (116903/1000000)⟩, ⟨356, false, (619409/1000000)⟩, ⟨56, true, (6411/50000)⟩, ⟨247, true, (6733/50000)⟩, ⟨156, true, (1443/8000)⟩, ⟨568, true, (38013/125000)⟩, ⟨468, true, (192307/1000000)⟩, ⟨367, true, (34393/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 70, 20, 39, 107, 19, 93], ⟨237, true, (169367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [60, 84, 92, 0, 108, 66], ⟨37, false, (642413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 85, 93, 1, 17, 38, 73], ⟨179, true, (67721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 84, 93, 3, 40, 85, 74], ⟨569, true, (1283/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [61, 82, 95, 7, 108, 25, 42], ⟨79, true, (2527/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 83, 96, 8, 93, 78, 1], ⟨679, true, (127273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 19, 96, 49, 99, 91, 47], ⟨368, true, (98799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 82, 23, 10, 44, 83, 78], ⟨579, true, (4947/50000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (4947/50000)⟩, ⟨368, true, (98799/1000000)⟩, ⟨679, true, (127273/1000000)⟩, ⟨79, true, (2527/15625)⟩, ⟨569, true, (1283/10000)⟩, ⟨179, true, (67721/500000)⟩, ⟨37, false, (642413/1000000)⟩, ⟨237, true, (169367/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 17, 96, 98, 100, 25], ⟨246, true, (178561/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 18, 97, 99, 51, 95, 23], ⟨346, true, (56527/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [62, 19, 98, 100, 66, 45], ⟨146, false, (540081/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 20, 99, 101, 102, 38, 3], ⟨567, true, (24959/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 87, 40, 52, 94, 88, 83], ⟨579, true, (113323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 85, 93, 53, 115, 36, 110], ⟨17, true, (73607/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 86, 94, 54, 14, 5, 102], ⟨267, true, (6711/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 87, 95, 55, 96, 28, 24], ⟨167, true, (126471/1000000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (126471/1000000)⟩, ⟨267, true, (6711/62500)⟩, ⟨17, true, (73607/500000)⟩, ⟨579, true, (113323/1000000)⟩, ⟨567, true, (24959/250000)⟩, ⟨146, false, (540081/1000000)⟩, ⟨346, true, (56527/250000)⟩, ⟨246, true, (178561/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨167, true, (126471/1000000)⟩, ⟨267, true, (6711/62500)⟩, ⟨17, true, (73607/500000)⟩, ⟨579, true, (113323/1000000)⟩, ⟨567, true, (24959/250000)⟩, ⟨146, false, (540081/1000000)⟩, ⟨346, true, (56527/250000)⟩, ⟨368, true, (98799/1000000)⟩, ⟨679, true, (127273/1000000)⟩, ⟨79, true, (2527/15625)⟩, ⟨179, true, (67721/500000)⟩, ⟨37, false, (642413/1000000)⟩, ⟨237, true, (169367/1000000)⟩, ⟨236, true, (116903/1000000)⟩, ⟨356, false, (619409/1000000)⟩, ⟨56, true, (6411/50000)⟩, ⟨156, true, (1443/8000)⟩, ⟨468, true, (192307/1000000)⟩, ⟨367, true, (34393/250000)⟩, ⟨169, true, (135717/1000000)⟩, ⟨15, true, (59091/500000)⟩, ⟨278, true, (29837/200000)⟩, ⟨78, true, (37139/125000)⟩, ⟨256, true, (6189/50000)⟩, ⟨358, true, (101433/1000000)⟩, ⟨149, true, (131981/1000000)⟩, ⟨138, true, (12171/100000)⟩, ⟨589, false, (114472911899/200000000000)⟩, ⟨148, false, (90811/125000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (624657/1000000)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨128, false, (199464221779/250000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨235, false, (372013/500000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨27, false, (31833191767/62500000000)⟩, ⟨25, false, (20492277457/31250000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨345, true, (127961/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 27, 28, 36, 45, 50, 51, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 119, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 4, 18, 60, 77, 15], ⟨57, true, (131109/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 1, 53, 54, 64, 7], ⟨347, true, (133599/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 2, 54, 55, 64, 28, 9], ⟨378, true, (49471/500000)⟩⟩, ⟨.polynomial 45, [80, 33], ⟨39, true, (358073/1000000)⟩⟩, ⟨.polynomial 46, [77, 31], ⟨89, true, (77239/200000)⟩⟩, ⟨.polynomial 47, [73, 33], ⟨128, true, (30331/100000)⟩⟩, ⟨.polynomial 48, [74, 40], ⟨249, true, (399067/1000000)⟩⟩, ⟨.polynomial 49, [85, 22, 30], ⟨25, true, (69/200)⟩⟩]
def state9 : List Endpoint := [⟨25, true, (69/200)⟩, ⟨249, true, (399067/1000000)⟩, ⟨128, true, (30331/100000)⟩, ⟨89, true, (77239/200000)⟩, ⟨39, true, (358073/1000000)⟩, ⟨378, true, (49471/500000)⟩, ⟨347, true, (133599/1000000)⟩, ⟨57, true, (131109/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [86, 79, 9], ⟨27, true, (4584/15625)⟩⟩, ⟨.polynomial 51, [85, 80, 27], ⟨37, true, (80893/250000)⟩⟩, ⟨.polynomial 52, [84, 9, 66], ⟨45, true, (317109/1000000)⟩⟩, ⟨.polynomial 53, [85, 13, 64], ⟨14, true, (166607/500000)⟩⟩, ⟨.polynomial 54, [87, 82, 29], ⟨48, true, (378307/1000000)⟩⟩, ⟨.polynomial 55, [87, 22, 64], ⟨49, true, (21733/62500)⟩⟩, ⟨.polynomial 56, [26, 81, 74], ⟨235, true, (355367/1000000)⟩⟩, ⟨.polynomial 57, [28, 81, 74], ⟨123, true, (302903/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (302903/1000000)⟩, ⟨235, true, (355367/1000000)⟩, ⟨49, true, (21733/62500)⟩, ⟨48, true, (378307/1000000)⟩, ⟨14, true, (166607/500000)⟩, ⟨45, true, (317109/1000000)⟩, ⟨37, true, (80893/250000)⟩, ⟨27, true, (4584/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [39, 82, 32], ⟨125, true, (79431/200000)⟩⟩, ⟨.polynomial 59, [84, 38, 66], ⟨258, true, (67037/200000)⟩⟩, ⟨.polynomial 60, [84, 83, 37], ⟨129, true, (321717/1000000)⟩⟩, ⟨.polynomial 61, [17, 77, 70], ⟨349, true, (319599/1000000)⟩⟩, ⟨.polynomial 62, [80, 78, 23], ⟨359, true, (299323/1000000)⟩⟩, ⟨.polynomial 63, [74, 73, 21], ⟨146, true, (312471/1000000)⟩⟩, ⟨.polynomial 64, [74, 73, 30], ⟨469, true, (313273/1000000)⟩⟩, ⟨.polynomial 2, [12, 93, 98, 96, 65], ⟨56, true, (25887/200000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (25887/200000)⟩, ⟨469, true, (313273/1000000)⟩, ⟨146, true, (312471/1000000)⟩, ⟨359, true, (299323/1000000)⟩, ⟨349, true, (319599/1000000)⟩, ⟨129, true, (321717/1000000)⟩, ⟨258, true, (67037/200000)⟩, ⟨125, true, (79431/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [92, 89, 17, 90, 58], ⟨246, true, (185357/1000000)⟩⟩, ⟨.polynomial 4, [105, 49, 102, 94, 65], ⟨38, true, (3977/40000)⟩⟩, ⟨.polynomial 7, [94, 78, 1, 79, 31], ⟨247, true, (75711/500000)⟩⟩, ⟨.polynomial 9, [104, 77, 47, 6, 58], ⟨59, true, (57289/500000)⟩⟩, ⟨.polynomial 65, [105, 32, 4, 88, 42], ⟨57, true, (32823/250000)⟩⟩, ⟨.polynomial 10, [14, 79, 12, 8, 60], ⟨259, true, (8711/50000)⟩⟩, ⟨.polynomial 66, [14, 55, 11, 93, 68], ⟨139, true, (25477/100000)⟩⟩, ⟨.polynomial 12, [99, 81, 12, 88, 67], ⟨149, true, (139893/1000000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (139893/1000000)⟩, ⟨139, true, (25477/100000)⟩, ⟨259, true, (8711/50000)⟩, ⟨57, true, (32823/250000)⟩, ⟨59, true, (57289/500000)⟩, ⟨247, true, (75711/500000)⟩, ⟨38, true, (3977/40000)⟩, ⟨246, true, (185357/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [6, 87, 105, 94, 74], ⟨358, true, (1587/15625)⟩⟩, ⟨.polynomial 16, [99, 19, 98, 21, 14, 108, 81], ⟨169, true, (140891/1000000)⟩⟩, ⟨.polynomial 17, [22, 101, 87, 26, 108, 17, 73], ⟨17, true, (155437/1000000)⟩⟩, ⟨.polynomial 67, [110, 16, 12, 114, 21, 101, 73], ⟨69, true, (107379/1000000)⟩⟩, ⟨.polynomial 20, [97, 101, 86, 49, 15, 102, 65], ⟨256, true, (129741/1000000)⟩⟩, ⟨.polynomial 21, [16, 28, 9, 49, 33, 104, 81], ⟨279, true, (8057/50000)⟩⟩, ⟨.polynomial 68, [88, 107, 7, 20, 17, 32, 69], ⟨289, true, (211953/1000000)⟩⟩, ⟨.polynomial 23, [110, 0, 61, 104, 109, 1, 84], ⟨678, true, (62677/500000)⟩⟩]
def state13 : List Endpoint := [⟨678, true, (62677/500000)⟩, ⟨289, true, (211953/1000000)⟩, ⟨279, true, (8057/50000)⟩, ⟨256, true, (129741/1000000)⟩, ⟨69, true, (107379/1000000)⟩, ⟨17, true, (155437/1000000)⟩, ⟨169, true, (140891/1000000)⟩, ⟨358, true, (1587/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨678, true, (62677/500000)⟩, ⟨279, true, (8057/50000)⟩, ⟨256, true, (129741/1000000)⟩, ⟨69, true, (107379/1000000)⟩, ⟨17, true, (155437/1000000)⟩, ⟨169, true, (140891/1000000)⟩, ⟨358, true, (1587/15625)⟩, ⟨149, true, (139893/1000000)⟩, ⟨139, true, (25477/100000)⟩, ⟨259, true, (8711/50000)⟩, ⟨57, true, (32823/250000)⟩, ⟨59, true, (57289/500000)⟩, ⟨247, true, (75711/500000)⟩, ⟨38, true, (3977/40000)⟩, ⟨56, true, (25887/200000)⟩, ⟨469, true, (313273/1000000)⟩, ⟨146, true, (312471/1000000)⟩, ⟨359, true, (299323/1000000)⟩, ⟨349, true, (319599/1000000)⟩, ⟨129, true, (321717/1000000)⟩, ⟨123, true, (302903/1000000)⟩, ⟨235, true, (355367/1000000)⟩, ⟨49, true, (21733/62500)⟩, ⟨48, true, (378307/1000000)⟩, ⟨37, true, (80893/250000)⟩, ⟨25, true, (69/200)⟩, ⟨89, true, (77239/200000)⟩, ⟨378, true, (49471/500000)⟩, ⟨347, true, (133599/1000000)⟩, ⟨267, true, (6711/62500)⟩, ⟨579, true, (113323/1000000)⟩, ⟨179, true, (67721/500000)⟩, ⟨37, false, (642413/1000000)⟩, ⟨237, true, (169367/1000000)⟩, ⟨78, true, (37139/125000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨128, false, (199464221779/250000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨235, false, (372013/500000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨27, false, (31833191767/62500000000)⟩, ⟨25, false, (20492277457/31250000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨345, true, (127961/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 32, 35, 37, 38, 41, 43, 50, 51, 52, 62, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [73, 63, 7, 33, 19, 28, 42], ⟨137, true, (40661/250000)⟩⟩, ⟨.polynomial 26, [74, 31, 8, 73, 20, 62, 43], ⟨157, true, (30139/200000)⟩⟩, ⟨.polynomial 69, [87, 56, 23, 36, 27, 29, 51], ⟨278, true, (85069/500000)⟩⟩, ⟨.polynomial 70, [86, 6, 73], ⟨29, true, (293379/1000000)⟩⟩, ⟨.polynomial 30, [83, 14, 65], ⟨45, true, (79323/250000)⟩⟩, ⟨.polynomial 31, [84, 9, 63], ⟨14, true, (341437/1000000)⟩⟩, ⟨.polynomial 34, [82, 81, 6], ⟨78, true, (155677/500000)⟩⟩, ⟨.polynomial 37, [19, 8, 63], ⟨249, true, (202781/500000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (202781/500000)⟩, ⟨78, true, (155677/500000)⟩, ⟨14, true, (341437/1000000)⟩, ⟨45, true, (79323/250000)⟩, ⟨29, true, (293379/1000000)⟩, ⟨278, true, (85069/500000)⟩, ⟨157, true, (30139/200000)⟩, ⟨137, true, (40661/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [80, 5, 62], ⟨258, true, (178069/500000)⟩⟩, ⟨.polynomial 39, [80, 79, 14], ⟨129, true, (326891/1000000)⟩⟩, ⟨.polynomial 72, [33, 63], ⟨248, true, (66779/500000)⟩⟩, ⟨.polynomial 43, [5, 59], ⟨15, true, (126181/1000000)⟩⟩, ⟨.polynomial 73, [33, 56], ⟨234, true, (65931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [64, 42, 89, 96, 90, 3, 44], ⟨169, true, (4483/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 84, 17, 97, 96, 35, 31], ⟨356, true, (192623/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [65, 85, 18, 98, 39, 48, 78], ⟨367, true, (76309/500000)⟩⟩]
def state15 : List Endpoint := [⟨367, true, (76309/500000)⟩, ⟨356, true, (192623/500000)⟩, ⟨169, true, (4483/31250)⟩, ⟨234, true, (65931/500000)⟩, ⟨15, true, (126181/1000000)⟩, ⟨248, true, (66779/500000)⟩, ⟨129, true, (326891/1000000)⟩, ⟨258, true, (178069/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 1, 30, 97, 39, 83, 76], ⟨468, true, (219041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [66, 2, 31, 98, 95, 23], ⟨568, true, (80417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [50, 2, 94, 99, 6, 84, 16], ⟨156, true, (190559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [51, 3, 95, 100, 30, 36, 49], ⟨569, true, (140547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [67, 3, 95, 100, 15, 98], ⟨56, true, (64729/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [68, 4, 96, 101, 70, 90, 27], ⟨356, false, (9678/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [68, 4, 97, 1, 107, 43, 96], ⟨236, true, (60437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [69, 77, 16, 33, 108, 44, 97], ⟨237, true, (186319/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (186319/1000000)⟩, ⟨236, true, (60437/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨56, true, (64729/500000)⟩, ⟨569, true, (140547/1000000)⟩, ⟨156, true, (190559/1000000)⟩, ⟨568, true, (80417/250000)⟩, ⟨468, true, (219041/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [69, 89, 96, 0, 14, 32, 79], ⟨179, true, (28491/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [69, 86, 97, 37, 21, 47, 36], ⟨79, true, (87061/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [70, 87, 98, 38, 96, 41, 6], ⟨679, true, (136029/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 13, 97, 98, 100, 19], ⟨246, true, (93229/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 14, 98, 99, 15, 96, 46], ⟨346, true, (733/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [68, 15, 99, 100, 72, 36], ⟨146, false, (538739/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [69, 16, 100, 101, 102, 28, 60], ⟨567, true, (106229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [69, 89, 30, 59, 48, 90, 86], ⟨579, true, (14443/125000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (14443/125000)⟩, ⟨567, true, (106229/1000000)⟩, ⟨146, false, (538739/1000000)⟩, ⟨346, true, (733/3125)⟩, ⟨246, true, (93229/500000)⟩, ⟨679, true, (136029/1000000)⟩, ⟨79, true, (87061/500000)⟩, ⟨179, true, (28491/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨579, true, (14443/125000)⟩, ⟨567, true, (106229/1000000)⟩, ⟨146, false, (538739/1000000)⟩, ⟨346, true, (733/3125)⟩, ⟨246, true, (93229/500000)⟩, ⟨679, true, (136029/1000000)⟩, ⟨79, true, (87061/500000)⟩, ⟨179, true, (28491/200000)⟩, ⟨237, true, (186319/1000000)⟩, ⟨236, true, (60437/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨56, true, (64729/500000)⟩, ⟨569, true, (140547/1000000)⟩, ⟨156, true, (190559/1000000)⟩, ⟨468, true, (219041/1000000)⟩, ⟨367, true, (76309/500000)⟩, ⟨169, true, (4483/31250)⟩, ⟨15, true, (126181/1000000)⟩, ⟨248, true, (66779/500000)⟩, ⟨129, true, (326891/1000000)⟩, ⟨258, true, (178069/500000)⟩, ⟨78, true, (155677/500000)⟩, ⟨14, true, (341437/1000000)⟩, ⟨29, true, (293379/1000000)⟩, ⟨279, true, (8057/50000)⟩, ⟨256, true, (129741/1000000)⟩, ⟨358, true, (1587/15625)⟩, ⟨149, true, (139893/1000000)⟩, ⟨259, true, (8711/50000)⟩, ⟨38, true, (3977/40000)⟩, ⟨146, true, (312471/1000000)⟩, ⟨123, true, (302903/1000000)⟩, ⟨89, true, (77239/200000)⟩, ⟨347, true, (133599/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨128, false, (199464221779/250000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨235, false, (372013/500000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨27, false, (31833191767/62500000000)⟩, ⟨25, false, (20492277457/31250000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 25, 26, 28, 33, 34, 38, 39, 41, 45, 48, 52, 58, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 55, 62, 33, 31, 71, 19], ⟨127, true, (179397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [37, 56, 63, 34, 10, 5, 69], ⟨267, true, (21787/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 57, 64, 35, 65, 32, 18], ⟨167, true, (8209/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 4, 18, 67, 83, 14], ⟨57, true, (69231/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 60, 61, 75, 8], ⟨247, true, (151989/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 2, 61, 62, 72, 8], ⟨347, true, (135391/1000000)⟩⟩, ⟨.polynomial 49, [87, 17, 31], ⟨25, true, (352199/1000000)⟩⟩, ⟨.polynomial 51, [86, 81, 22], ⟨37, true, (169309/500000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (169309/500000)⟩, ⟨25, true, (352199/1000000)⟩, ⟨347, true, (135391/1000000)⟩, ⟨247, true, (151989/1000000)⟩, ⟨57, true, (69231/500000)⟩, ⟨167, true, (8209/62500)⟩, ⟨267, true, (21787/200000)⟩, ⟨127, true, (179397/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [85, 4, 68], ⟨45, true, (162231/500000)⟩⟩, ⟨.polynomial 54, [87, 82, 23], ⟨48, true, (405041/1000000)⟩⟩, ⟨.polynomial 55, [87, 16, 65], ⟨49, true, (180061/500000)⟩⟩, ⟨.polynomial 56, [19, 81, 75], ⟨235, true, (372319/1000000)⟩⟩, ⟨.polynomial 57, [21, 81, 75], ⟨123, true, (153437/500000)⟩⟩, ⟨.polynomial 74, [8, 37, 68], ⟨249, true, (406129/1000000)⟩⟩, ⟨.polynomial 58, [39, 83, 27], ⟨125, true, (4133/10000)⟩⟩, ⟨.polynomial 60, [84, 83, 31], ⟨129, true, (20591/62500)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (20591/62500)⟩, ⟨125, true, (4133/10000)⟩, ⟨249, true, (406129/1000000)⟩, ⟨123, true, (153437/500000)⟩, ⟨235, true, (372319/1000000)⟩, ⟨49, true, (180061/500000)⟩, ⟨48, true, (405041/1000000)⟩, ⟨45, true, (162231/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [10, 78, 71], ⟨349, true, (321391/1000000)⟩⟩, ⟨.polynomial 62, [81, 79, 17], ⟨359, true, (37693/125000)⟩⟩, ⟨.polynomial 63, [75, 74, 15], ⟨146, true, (9917/31250)⟩⟩, ⟨.polynomial 64, [75, 74, 24], ⟨469, true, (322029/1000000)⟩⟩, ⟨.polynomial 75, [103, 96, 13, 49, 68], ⟨28, true, (14271/125000)⟩⟩, ⟨.polynomial 2, [12, 94, 99, 97, 67], ⟨56, true, (16297/125000)⟩⟩, ⟨.polynomial 76, [9, 40, 94, 93, 61], ⟨234, true, (132263/1000000)⟩⟩, ⟨.polynomial 77, [11, 7, 10, 51, 63], ⟨239, true, (219131/1000000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (219131/1000000)⟩, ⟨234, true, (132263/1000000)⟩, ⟨56, true, (16297/125000)⟩, ⟨28, true, (14271/125000)⟩, ⟨469, true, (322029/1000000)⟩, ⟨146, true, (9917/31250)⟩, ⟨359, true, (37693/125000)⟩, ⟨349, true, (321391/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [95, 92, 10, 93, 62], ⟨246, true, (93277/500000)⟩⟩, ⟨.polynomial 4, [108, 51, 105, 97, 69], ⟨38, true, (49721/500000)⟩⟩, ⟨.polynomial 7, [97, 82, 1, 83, 28], ⟨247, true, (30401/200000)⟩⟩, ⟨.polynomial 9, [107, 81, 44, 9, 62], ⟨59, true, (23529/200000)⟩⟩, ⟨.polynomial 65, [108, 29, 6, 92, 38], ⟨57, true, (693/5000)⟩⟩, ⟨.polynomial 10, [17, 83, 14, 11, 64], ⟨259, true, (91311/500000)⟩⟩, ⟨.polynomial 66, [17, 57, 14, 97, 72], ⟨139, true, (131619/500000)⟩⟩, ⟨.polynomial 12, [102, 85, 15, 92, 71], ⟨149, true, (141327/1000000)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (141327/1000000)⟩, ⟨139, true, (131619/500000)⟩, ⟨259, true, (91311/500000)⟩, ⟨57, true, (693/5000)⟩, ⟨59, true, (23529/200000)⟩, ⟨247, true, (30401/200000)⟩, ⟨38, true, (49721/500000)⟩, ⟨246, true, (93277/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [6, 91, 108, 98, 78], ⟨358, true, (10157/100000)⟩⟩, ⟨.polynomial 16, [102, 22, 101, 55, 17, 111, 85], ⟨169, true, (36219/250000)⟩⟩, ⟨.polynomial 17, [56, 104, 91, 27, 111, 19, 77], ⟨17, true, (4/25)⟩⟩, ⟨.polynomial 67, [113, 19, 15, 117, 24, 104, 77], ⟨69, true, (13817/125000)⟩⟩, ⟨.polynomial 20, [101, 104, 90, 45, 18, 105, 70], ⟨256, true, (8161/62500)⟩⟩, ⟨.polynomial 78, [91, 45, 6, 107, 19, 36, 72], ⟨279, true, (172011/1000000)⟩⟩, ⟨.polynomial 79, [5, 61, 114, 14, 12, 8, 86], ⟨289, true, (57347/250000)⟩⟩, ⟨.polynomial 23, [113, 0, 60, 107, 112, 1, 88], ⟨678, true, (133313/1000000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (133313/1000000)⟩, ⟨289, true, (57347/250000)⟩, ⟨279, true, (172011/1000000)⟩, ⟨256, true, (8161/62500)⟩, ⟨69, true, (13817/125000)⟩, ⟨17, true, (4/25)⟩, ⟨169, true, (36219/250000)⟩, ⟨358, true, (10157/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨678, true, (133313/1000000)⟩, ⟨279, true, (172011/1000000)⟩, ⟨256, true, (8161/62500)⟩, ⟨69, true, (13817/125000)⟩, ⟨17, true, (4/25)⟩, ⟨169, true, (36219/250000)⟩, ⟨358, true, (10157/100000)⟩, ⟨149, true, (141327/1000000)⟩, ⟨57, true, (693/5000)⟩, ⟨59, true, (23529/200000)⟩, ⟨247, true, (30401/200000)⟩, ⟨38, true, (49721/500000)⟩, ⟨234, true, (132263/1000000)⟩, ⟨56, true, (16297/125000)⟩, ⟨28, true, (14271/125000)⟩, ⟨469, true, (322029/1000000)⟩, ⟨146, true, (9917/31250)⟩, ⟨359, true, (37693/125000)⟩, ⟨349, true, (321391/1000000)⟩, ⟨129, true, (20591/62500)⟩, ⟨123, true, (153437/500000)⟩, ⟨235, true, (372319/1000000)⟩, ⟨49, true, (180061/500000)⟩, ⟨48, true, (405041/1000000)⟩, ⟨37, true, (169309/500000)⟩, ⟨347, true, (135391/1000000)⟩, ⟨267, true, (21787/200000)⟩, ⟨579, true, (14443/125000)⟩, ⟨567, true, (106229/1000000)⟩, ⟨179, true, (28491/200000)⟩, ⟨237, true, (186319/1000000)⟩, ⟨356, false, (9678/15625)⟩, ⟨569, true, (140547/1000000)⟩, ⟨258, true, (178069/500000)⟩, ⟨29, true, (293379/1000000)⟩, ⟨89, true, (77239/200000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨27, false, (31833191767/62500000000)⟩, ⟨25, false, (20492277457/31250000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 32, 34, 38, 40, 41, 47, 48, 50, 52, 60, 63, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 80, [14, 17, 35, 21, 34, 6, 48], ⟨289, true, (29817/125000)⟩⟩, ⟨.polynomial 24, [72, 63, 8, 31, 20, 26, 43], ⟨137, true, (20991/125000)⟩⟩, ⟨.polynomial 26, [73, 29, 9, 72, 21, 62, 44], ⟨157, true, (153663/1000000)⟩⟩, ⟨.polynomial 81, [36, 6, 79, 71, 17, 35, 54], ⟨689, true, (7317/40000)⟩⟩, ⟨.polynomial 82, [16, 9, 71, 72, 24, 19, 47], ⟨369, true, (198691/1000000)⟩⟩, ⟨.polynomial 70, [86, 8, 73], ⟨29, true, (37067/125000)⟩⟩, ⟨.polynomial 83, [54, 14, 70], ⟨37, false, (640439/1000000)⟩⟩, ⟨.polynomial 30, [84, 15, 67], ⟨45, true, (1623/5000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (1623/5000)⟩, ⟨37, false, (640439/1000000)⟩, ⟨29, true, (37067/125000)⟩, ⟨369, true, (198691/1000000)⟩, ⟨689, true, (7317/40000)⟩, ⟨157, true, (153663/1000000)⟩, ⟨137, true, (20991/125000)⟩, ⟨289, true, (29817/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [85, 12, 65], ⟨14, true, (173/500)⟩⟩, ⟨.polynomial 34, [83, 82, 9], ⟨78, true, (319313/1000000)⟩⟩, ⟨.polynomial 84, [83, 13, 6], ⟨89, true, (386461/1000000)⟩⟩, ⟨.polynomial 37, [21, 12, 66], ⟨249, true, (52127/125000)⟩⟩, ⟨.polynomial 39, [81, 80, 17], ⟨129, true, (82719/250000)⟩⟩, ⟨.polynomial 85, [41, 66, 13], ⟨568, true, (166271/500000)⟩⟩, ⟨.polynomial 43, [5, 61], ⟨15, true, (31967/250000)⟩⟩, ⟨.polynomial 73, [36, 59], ⟨234, true, (138153/1000000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (138153/1000000)⟩, ⟨15, true, (31967/250000)⟩, ⟨568, true, (166271/500000)⟩, ⟨129, true, (82719/250000)⟩, ⟨249, true, (52127/125000)⟩, ⟨89, true, (386461/1000000)⟩, ⟨78, true, (319313/1000000)⟩, ⟨14, true, (173/500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [66, 42, 90, 97, 91, 3, 45], ⟨169, true, (18183/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 85, 20, 98, 97, 38, 34], ⟨356, true, (195341/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 86, 21, 99, 42, 48, 80], ⟨367, true, (31937/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [67, 1, 32, 98, 30, 64], ⟨68, false, (168727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 2, 33, 99, 43, 86, 79], ⟨468, true, (232797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 2, 95, 100, 6, 86, 18], ⟨156, true, (96193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 3, 96, 101, 31, 39, 49], ⟨569, true, (143077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [69, 2, 96, 101, 15, 99], ⟨56, true, (65197/500000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (65197/500000)⟩, ⟨569, true, (143077/1000000)⟩, ⟨156, true, (96193/500000)⟩, ⟨468, true, (232797/1000000)⟩, ⟨68, false, (168727/500000)⟩, ⟨367, true, (31937/200000)⟩, ⟨356, true, (195341/500000)⟩, ⟨169, true, (18183/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 10, 97, 0, 107, 45, 96], ⟨236, true, (4907/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [70, 78, 15, 33, 108, 46, 97], ⟨237, true, (24361/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [70, 86, 96, 36, 20, 48, 35], ⟨79, true, (178551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [71, 87, 97, 37, 95, 42, 4], ⟨679, true, (27587/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [68, 11, 96, 97, 99, 16], ⟨246, true, (188401/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [69, 12, 97, 98, 13, 96, 47], ⟨346, true, (239021/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [70, 13, 98, 99, 73, 37], ⟨146, false, (8414/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [71, 14, 99, 100, 101, 28, 58], ⟨567, true, (107109/1000000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (107109/1000000)⟩, ⟨146, false, (8414/15625)⟩, ⟨346, true, (239021/1000000)⟩, ⟨246, true, (188401/1000000)⟩, ⟨679, true, (27587/200000)⟩, ⟨79, true, (178551/1000000)⟩, ⟨237, true, (24361/125000)⟩, ⟨236, true, (4907/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨567, true, (107109/1000000)⟩, ⟨146, false, (8414/15625)⟩, ⟨346, true, (239021/1000000)⟩, ⟨246, true, (188401/1000000)⟩, ⟨679, true, (27587/200000)⟩, ⟨79, true, (178551/1000000)⟩, ⟨237, true, (24361/125000)⟩, ⟨236, true, (4907/40000)⟩, ⟨56, true, (65197/500000)⟩, ⟨569, true, (143077/1000000)⟩, ⟨156, true, (96193/500000)⟩, ⟨468, true, (232797/1000000)⟩, ⟨68, false, (168727/500000)⟩, ⟨367, true, (31937/200000)⟩, ⟨169, true, (18183/125000)⟩, ⟨234, true, (138153/1000000)⟩, ⟨15, true, (31967/250000)⟩, ⟨129, true, (82719/250000)⟩, ⟨89, true, (386461/1000000)⟩, ⟨78, true, (319313/1000000)⟩, ⟨14, true, (173/500)⟩, ⟨29, true, (37067/125000)⟩, ⟨369, true, (198691/1000000)⟩, ⟨137, true, (20991/125000)⟩, ⟨289, true, (29817/125000)⟩, ⟨279, true, (172011/1000000)⟩, ⟨256, true, (8161/62500)⟩, ⟨358, true, (10157/100000)⟩, ⟨149, true, (141327/1000000)⟩, ⟨38, true, (49721/500000)⟩, ⟨146, true, (9917/31250)⟩, ⟨359, true, (37693/125000)⟩, ⟨123, true, (153437/500000)⟩, ⟨347, true, (135391/1000000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 26, 27, 30, 31, 33, 34, 38, 39, 43, 48, 49, 52, 57, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 54, 23, 33, 31, 55, 51], ⟨579, true, (115787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [38, 53, 60, 34, 33, 69, 18], ⟨127, true, (362307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [39, 54, 61, 35, 9, 5, 67], ⟨267, true, (109427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 55, 62, 36, 63, 33, 17], ⟨167, true, (26499/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [38, 4, 17, 65, 80, 12], ⟨57, true, (34897/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [39, 5, 18, 66, 34, 49, 17], ⟨78, false, (626033/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 59, 60, 74, 9], ⟨247, true, (152393/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 60, 61, 71, 9], ⟨347, true, (68111/500000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (68111/500000)⟩, ⟨247, true, (152393/1000000)⟩, ⟨78, false, (626033/1000000)⟩, ⟨57, true, (34897/250000)⟩, ⟨167, true, (26499/200000)⟩, ⟨267, true, (109427/1000000)⟩, ⟨127, true, (362307/1000000)⟩, ⟨579, true, (115787/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [85, 16, 34], ⟨25, true, (35397/100000)⟩⟩, ⟨.polynomial 50, [86, 80, 6], ⟨27, true, (295427/1000000)⟩⟩, ⟨.polynomial 51, [85, 81, 23], ⟨37, true, (69137/200000)⟩⟩, ⟨.polynomial 52, [84, 6, 68], ⟨45, true, (81397/250000)⟩⟩, ⟨.polynomial 54, [86, 82, 23], ⟨48, true, (418797/1000000)⟩⟩, ⟨.polynomial 55, [86, 18, 65], ⟨49, true, (364551/1000000)⟩⟩, ⟨.polynomial 56, [20, 81, 75], ⟨235, true, (47611/125000)⟩⟩, ⟨.polynomial 57, [22, 81, 75], ⟨123, true, (12347/40000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (12347/40000)⟩, ⟨235, true, (47611/125000)⟩, ⟨49, true, (364551/1000000)⟩, ⟨48, true, (418797/1000000)⟩, ⟨45, true, (81397/250000)⟩, ⟨37, true, (69137/200000)⟩, ⟨27, true, (295427/1000000)⟩, ⟨25, true, (35397/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [9, 41, 68], ⟨249, true, (104351/250000)⟩⟩, ⟨.polynomial 58, [43, 83, 27], ⟨125, true, (207981/500000)⟩⟩, ⟨.polynomial 60, [84, 83, 32], ⟨129, true, (41433/125000)⟩⟩, ⟨.polynomial 61, [11, 78, 71], ⟨349, true, (161111/500000)⟩⟩, ⟨.polynomial 62, [81, 79, 19], ⟨359, true, (301787/1000000)⟩⟩, ⟨.polynomial 63, [75, 74, 17], ⟨146, true, (63699/200000)⟩⟩, ⟨.polynomial 64, [75, 74, 26], ⟨469, true, (64787/200000)⟩⟩, ⟨.polynomial 75, [102, 95, 14, 52, 70], ⟨28, true, (114377/1000000)⟩⟩]
def state29 : List Endpoint := [⟨28, true, (114377/1000000)⟩, ⟨469, true, (64787/200000)⟩, ⟨146, true, (63699/200000)⟩, ⟨359, true, (301787/1000000)⟩, ⟨349, true, (161111/500000)⟩, ⟨129, true, (41433/125000)⟩, ⟨125, true, (207981/500000)⟩, ⟨249, true, (104351/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 2, [12, 94, 98, 96, 69], ⟨56, true, (3263/25000)⟩⟩, ⟨.polynomial 3, [93, 90, 8, 91, 64], ⟨246, true, (94233/500000)⟩⟩, ⟨.polynomial 7, [94, 79, 0, 80, 27], ⟨247, true, (38101/250000)⟩⟩, ⟨.polynomial 9, [103, 78, 43, 6, 63], ⟨59, true, (14783/125000)⟩⟩, ⟨.polynomial 65, [104, 28, 3, 89, 62], ⟨57, true, (139607/1000000)⟩⟩, ⟨.polynomial 66, [13, 57, 10, 93, 71], ⟨139, true, (265351/1000000)⟩⟩, ⟨.polynomial 12, [98, 81, 11, 88, 70], ⟨149, true, (141699/1000000)⟩⟩, ⟨.polynomial 16, [97, 17, 96, 51, 12, 105, 80], ⟨169, true, (146421/1000000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (146421/1000000)⟩, ⟨149, true, (141699/1000000)⟩, ⟨139, true, (265351/1000000)⟩, ⟨57, true, (139607/1000000)⟩, ⟨59, true, (14783/125000)⟩, ⟨247, true, (38101/250000)⟩, ⟨246, true, (94233/500000)⟩, ⟨56, true, (3263/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [52, 99, 86, 23, 105, 14, 75], ⟨17, true, (1613/10000)⟩⟩, ⟨.polynomial 67, [107, 14, 10, 111, 19, 99, 75], ⟨69, true, (111447/1000000)⟩⟩, ⟨.polynomial 20, [96, 99, 85, 41, 13, 100, 69], ⟨256, true, (130851/1000000)⟩⟩, ⟨.polynomial 78, [86, 41, 5, 102, 14, 33, 71], ⟨279, true, (87233/500000)⟩⟩, ⟨.polynomial 23, [107, 60, 55, 101, 106, 0, 84], ⟨678, true, (136971/1000000)⟩⟩, ⟨.polynomial 80, [13, 16, 55, 22, 58, 64, 84], ⟨289, true, (242919/1000000)⟩⟩, ⟨.polynomial 24, [106, 97, 7, 44, 19, 30, 79], ⟨137, true, (85099/500000)⟩⟩, ⟨.polynomial 26, [107, 38, 8, 106, 20, 96, 80], ⟨157, true, (77073/500000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (77073/500000)⟩, ⟨137, true, (85099/500000)⟩, ⟨289, true, (242919/1000000)⟩, ⟨678, true, (136971/1000000)⟩, ⟨279, true, (87233/500000)⟩, ⟨256, true, (130851/1000000)⟩, ⟨69, true, (111447/1000000)⟩, ⟨17, true, (1613/10000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨157, true, (77073/500000)⟩, ⟨137, true, (85099/500000)⟩, ⟨289, true, (242919/1000000)⟩, ⟨678, true, (136971/1000000)⟩, ⟨279, true, (87233/500000)⟩, ⟨256, true, (130851/1000000)⟩, ⟨69, true, (111447/1000000)⟩, ⟨17, true, (1613/10000)⟩, ⟨169, true, (146421/1000000)⟩, ⟨149, true, (141699/1000000)⟩, ⟨57, true, (139607/1000000)⟩, ⟨59, true, (14783/125000)⟩, ⟨247, true, (38101/250000)⟩, ⟨56, true, (3263/25000)⟩, ⟨469, true, (64787/200000)⟩, ⟨146, true, (63699/200000)⟩, ⟨359, true, (301787/1000000)⟩, ⟨349, true, (161111/500000)⟩, ⟨123, true, (12347/40000)⟩, ⟨235, true, (47611/125000)⟩, ⟨49, true, (364551/1000000)⟩, ⟨48, true, (418797/1000000)⟩, ⟨37, true, (69137/200000)⟩, ⟨27, true, (295427/1000000)⟩, ⟨347, true, (68111/500000)⟩, ⟨78, false, (626033/1000000)⟩, ⟨579, true, (115787/1000000)⟩, ⟨567, true, (107109/1000000)⟩, ⟨237, true, (24361/125000)⟩, ⟨569, true, (143077/1000000)⟩, ⟨234, true, (138153/1000000)⟩, ⟨369, true, (198691/1000000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 24, 25, 26, 27, 29, 30, 32, 34, 39, 40, 46, 49, 55, 62, 67, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 86, [32, 6, 72, 31, 33, 29, 47], ⟨689, true, (187421/1000000)⟩⟩, ⟨.polynomial 82, [31, 9, 65, 66, 19, 15, 43], ⟨369, true, (100659/500000)⟩⟩, ⟨.polynomial 70, [79, 8, 67], ⟨29, true, (297447/1000000)⟩⟩, ⟨.polynomial 83, [50, 13, 64], ⟨37, false, (79929/125000)⟩⟩, ⟨.polynomial 30, [77, 14, 61], ⟨45, true, (325607/1000000)⟩⟩, ⟨.polynomial 31, [78, 12, 59], ⟨14, true, (3473/10000)⟩⟩, ⟨.polynomial 34, [77, 76, 9], ⟨78, true, (322971/1000000)⟩⟩, ⟨.polynomial 84, [77, 13, 6], ⟨89, true, (97967/250000)⟩⟩]
def state32 : List Endpoint := [⟨89, true, (97967/250000)⟩, ⟨78, true, (322971/1000000)⟩, ⟨14, true, (3473/10000)⟩, ⟨45, true, (325607/1000000)⟩, ⟨37, false, (79929/125000)⟩, ⟨29, true, (297447/1000000)⟩, ⟨369, true, (100659/500000)⟩, ⟨689, true, (187421/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [20, 12, 60], ⟨249, true, (41987/100000)⟩⟩, ⟨.polynomial 39, [75, 74, 17], ⟨129, true, (332421/1000000)⟩⟩, ⟨.polynomial 85, [37, 60, 13], ⟨568, true, (8427/25000)⟩⟩, ⟨.polynomial 87, [34, 36], ⟨28, true, (57319/500000)⟩⟩, ⟨.polynomial 43, [6, 58], ⟨15, true, (32087/250000)⟩⟩, ⟨.polynomial 73, [32, 56], ⟨234, true, (35333/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 79, 20, 91, 90, 33, 30], ⟨356, true, (98219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 80, 21, 92, 37, 43, 74], ⟨367, true, (163099/1000000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (163099/1000000)⟩, ⟨356, true, (98219/250000)⟩, ⟨234, true, (35333/250000)⟩, ⟨15, true, (32087/250000)⟩, ⟨28, true, (57319/500000)⟩, ⟨568, true, (8427/25000)⟩, ⟨129, true, (332421/1000000)⟩, ⟨249, true, (41987/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [63, 1, 29, 91, 49, 60], ⟨68, false, (335091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 2, 30, 92, 38, 80, 73], ⟨468, true, (239779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 2, 89, 93, 5, 80, 18], ⟨156, true, (96449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 3, 90, 94, 30, 35, 45], ⟨569, true, (14347/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [65, 2, 90, 94, 15, 92], ⟨56, true, (130523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 10, 91, 0, 100, 40, 90], ⟨236, true, (24717/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 72, 15, 32, 101, 41, 91], ⟨237, true, (199217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [66, 80, 90, 35, 20, 43, 34], ⟨79, true, (89881/500000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (89881/500000)⟩, ⟨237, true, (199217/1000000)⟩, ⟨236, true, (24717/200000)⟩, ⟨56, true, (130523/1000000)⟩, ⟨569, true, (14347/100000)⟩, ⟨156, true, (96449/500000)⟩, ⟨468, true, (239779/1000000)⟩, ⟨68, false, (335091/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 81, 91, 36, 89, 38, 4], ⟨679, true, (27667/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 33, 90, 91, 93, 16], ⟨246, true, (37777/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [65, 34, 91, 92, 12, 90, 43], ⟨346, true, (241263/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 35, 92, 93, 69, 36], ⟨146, false, (538433/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [67, 36, 93, 94, 95, 28, 54], ⟨567, true, (3351/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 83, 30, 53, 45, 84, 80], ⟨579, true, (115813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 82, 89, 54, 48, 98, 20], ⟨127, true, (7277/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [68, 83, 90, 55, 9, 5, 96], ⟨267, true, (10961/100000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (10961/100000)⟩, ⟨127, true, (7277/20000)⟩, ⟨579, true, (115813/1000000)⟩, ⟨567, true, (3351/31250)⟩, ⟨146, false, (538433/1000000)⟩, ⟨346, true, (241263/1000000)⟩, ⟨246, true, (37777/200000)⟩, ⟨679, true, (27667/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 84, 91, 56, 92, 47, 40], ⟨167, true, (33223/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [67, 4, 17, 94, 109, 12], ⟨57, true, (69873/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [68, 5, 18, 95, 67, 78, 17], ⟨78, false, (156371/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 88, 89, 103, 9], ⟨247, true, (76247/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 89, 90, 100, 9], ⟨347, true, (1093/8000)⟩⟩, ⟨.polynomial 49, [114, 16, 42], ⟨25, true, (177187/500000)⟩⟩, ⟨.polynomial 50, [115, 109, 6], ⟨27, true, (29561/100000)⟩⟩, ⟨.polynomial 51, [114, 110, 23], ⟨37, true, (349099/1000000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (349099/1000000)⟩, ⟨27, true, (29561/100000)⟩, ⟨25, true, (177187/500000)⟩, ⟨347, true, (1093/8000)⟩, ⟨247, true, (76247/500000)⟩, ⟨78, false, (156371/250000)⟩, ⟨57, true, (69873/500000)⟩, ⟨167, true, (33223/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨37, true, (349099/1000000)⟩, ⟨27, true, (29561/100000)⟩, ⟨25, true, (177187/500000)⟩, ⟨347, true, (1093/8000)⟩, ⟨247, true, (76247/500000)⟩, ⟨78, false, (156371/250000)⟩, ⟨57, true, (69873/500000)⟩, ⟨167, true, (33223/250000)⟩, ⟨127, true, (7277/20000)⟩, ⟨579, true, (115813/1000000)⟩, ⟨567, true, (3351/31250)⟩, ⟨146, false, (538433/1000000)⟩, ⟨679, true, (27667/200000)⟩, ⟨79, true, (89881/500000)⟩, ⟨237, true, (199217/1000000)⟩, ⟨236, true, (24717/200000)⟩, ⟨569, true, (14347/100000)⟩, ⟨156, true, (96449/500000)⟩, ⟨468, true, (239779/1000000)⟩, ⟨234, true, (35333/250000)⟩, ⟨15, true, (32087/250000)⟩, ⟨28, true, (57319/500000)⟩, ⟨129, true, (332421/1000000)⟩, ⟨89, true, (97967/250000)⟩, ⟨78, true, (322971/1000000)⟩, ⟨14, true, (3473/10000)⟩, ⟨29, true, (297447/1000000)⟩, ⟨369, true, (100659/500000)⟩, ⟨289, true, (242919/1000000)⟩, ⟨279, true, (87233/500000)⟩, ⟨256, true, (130851/1000000)⟩, ⟨149, true, (141699/1000000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 26, 27, 28, 30, 32, 33, 34, 37, 38, 42, 44, 45, 49, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 52, [73, 6, 57], ⟨45, true, (162873/500000)⟩⟩, ⟨.polynomial 54, [75, 71, 19], ⟨48, true, (425779/1000000)⟩⟩, ⟨.polynomial 55, [75, 15, 54], ⟨49, true, (182881/500000)⟩⟩, ⟨.polynomial 56, [17, 70, 64], ⟨235, true, (385217/1000000)⟩⟩, ⟨.polynomial 57, [19, 70, 64], ⟨123, true, (61917/200000)⟩⟩, ⟨.polynomial 74, [9, 34, 57], ⟨249, true, (10499/25000)⟩⟩, ⟨.polynomial 58, [36, 72, 23], ⟨125, true, (416749/1000000)⟩⟩, ⟨.polynomial 61, [10, 66, 59], ⟨349, true, (2581/8000)⟩⟩]
def state37 : List Endpoint := [⟨349, true, (2581/8000)⟩, ⟨125, true, (416749/1000000)⟩, ⟨249, true, (10499/25000)⟩, ⟨123, true, (61917/200000)⟩, ⟨235, true, (385217/1000000)⟩, ⟨49, true, (182881/500000)⟩, ⟨48, true, (425779/1000000)⟩, ⟨45, true, (162873/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [69, 67, 17], ⟨359, true, (301813/1000000)⟩⟩, ⟨.polynomial 63, [63, 62, 16], ⟨146, true, (79723/250000)⟩⟩, ⟨.polynomial 64, [63, 62, 22], ⟨469, true, (64867/200000)⟩⟩, ⟨.polynomial 2, [10, 81, 85, 83, 56], ⟨56, true, (6527/50000)⟩⟩, ⟨.polynomial 3, [80, 77, 6, 78, 51], ⟨246, true, (1889/10000)⟩⟩, ⟨.polynomial 7, [81, 66, 0, 67, 24], ⟨247, true, (152497/1000000)⟩⟩, ⟨.polynomial 9, [90, 65, 34, 5, 50], ⟨59, true, (59217/500000)⟩⟩, ⟨.polynomial 65, [91, 25, 3, 76, 49], ⟨57, true, (34937/250000)⟩⟩]
def state38 : List Endpoint := [⟨57, true, (34937/250000)⟩, ⟨59, true, (59217/500000)⟩, ⟨247, true, (152497/1000000)⟩, ⟨246, true, (1889/10000)⟩, ⟨56, true, (6527/50000)⟩, ⟨469, true, (64867/200000)⟩, ⟨146, true, (79723/250000)⟩, ⟨359, true, (301813/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [11, 47, 38, 80, 58], ⟨139, true, (53251/200000)⟩⟩, ⟨.polynomial 12, [85, 68, 39, 75, 57], ⟨149, true, (35469/250000)⟩⟩, ⟨.polynomial 16, [84, 15, 83, 43, 40, 92, 67], ⟨169, true, (146909/1000000)⟩⟩, ⟨.polynomial 17, [44, 86, 73, 21, 92, 12, 62], ⟨17, true, (8083/50000)⟩⟩, ⟨.polynomial 67, [94, 42, 9, 98, 17, 86, 62], ⟨69, true, (6983/62500)⟩⟩, ⟨.polynomial 20, [83, 86, 72, 36, 12, 87, 56], ⟨256, true, (65489/500000)⟩⟩, ⟨.polynomial 78, [73, 36, 5, 89, 13, 30, 58], ⟨279, true, (175569/1000000)⟩⟩, ⟨.polynomial 23, [94, 51, 47, 88, 93, 0, 71], ⟨678, true, (69341/500000)⟩⟩]
def state39 : List Endpoint := [⟨678, true, (69341/500000)⟩, ⟨279, true, (175569/1000000)⟩, ⟨256, true, (65489/500000)⟩, ⟨69, true, (6983/62500)⟩, ⟨17, true, (8083/50000)⟩, ⟨169, true, (146909/1000000)⟩, ⟨149, true, (35469/250000)⟩, ⟨139, true, (53251/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [45, 15, 47, 20, 50, 56, 71], ⟨289, true, (123713/500000)⟩⟩, ⟨.polynomial 24, [93, 84, 7, 39, 47, 28, 66], ⟨137, true, (171329/1000000)⟩⟩, ⟨.polynomial 26, [94, 35, 8, 93, 48, 83, 67], ⟨157, true, (154299/1000000)⟩⟩, ⟨.polynomial 86, [59, 6, 99, 54, 60, 43, 74], ⟨689, true, (189589/1000000)⟩⟩, ⟨.polynomial 82, [47, 9, 92, 93, 23, 17, 70], ⟨369, true, (202437/1000000)⟩⟩, ⟨.polynomial 70, [106, 8, 94], ⟨29, true, (4652/15625)⟩⟩, ⟨.polynomial 83, [77, 14, 91], ⟨37, false, (639291/1000000)⟩⟩, ⟨.polynomial 30, [104, 15, 88], ⟨45, true, (81437/250000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (81437/250000)⟩, ⟨37, false, (639291/1000000)⟩, ⟨29, true, (4652/15625)⟩, ⟨369, true, (202437/1000000)⟩, ⟨689, true, (189589/1000000)⟩, ⟨157, true, (154299/1000000)⟩, ⟨137, true, (171329/1000000)⟩, ⟨289, true, (123713/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [105, 12, 86], ⟨14, true, (17383/50000)⟩⟩, ⟨.polynomial 34, [104, 103, 9], ⟨78, true, (162341/500000)⟩⟩, ⟨.polynomial 84, [104, 13, 6], ⟨89, true, (394317/1000000)⟩⟩, ⟨.polynomial 37, [21, 12, 87], ⟨249, true, (210533/500000)⟩⟩, ⟨.polynomial 39, [102, 101, 17], ⟨129, true, (332909/1000000)⟩⟩, ⟨.polynomial 85, [47, 87, 13], ⟨568, true, (169457/500000)⟩⟩, ⟨.polynomial 87, [39, 43], ⟨28, true, (114867/1000000)⟩⟩, ⟨.polynomial 43, [6, 85], ⟨15, true, (128481/1000000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (128481/1000000)⟩, ⟨28, true, (114867/1000000)⟩, ⟨568, true, (169457/500000)⟩, ⟨129, true, (332909/1000000)⟩, ⟨249, true, (210533/500000)⟩, ⟨89, true, (394317/1000000)⟩, ⟨78, true, (162341/500000)⟩, ⟨14, true, (17383/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨15, true, (128481/1000000)⟩, ⟨28, true, (114867/1000000)⟩, ⟨568, true, (169457/500000)⟩, ⟨129, true, (332909/1000000)⟩, ⟨249, true, (210533/500000)⟩, ⟨89, true, (394317/1000000)⟩, ⟨78, true, (162341/500000)⟩, ⟨14, true, (17383/50000)⟩, ⟨45, true, (81437/250000)⟩, ⟨37, false, (639291/1000000)⟩, ⟨29, true, (4652/15625)⟩, ⟨369, true, (202437/1000000)⟩, ⟨157, true, (154299/1000000)⟩, ⟨137, true, (171329/1000000)⟩, ⟨289, true, (123713/500000)⟩, ⟨279, true, (175569/1000000)⟩, ⟨256, true, (65489/500000)⟩, ⟨69, true, (6983/62500)⟩, ⟨169, true, (146909/1000000)⟩, ⟨149, true, (35469/250000)⟩, ⟨57, true, (34937/250000)⟩, ⟨59, true, (59217/500000)⟩, ⟨247, true, (152497/1000000)⟩, ⟨56, true, (6527/50000)⟩, ⟨469, true, (64867/200000)⟩, ⟨146, true, (79723/250000)⟩, ⟨359, true, (301813/1000000)⟩, ⟨349, true, (2581/8000)⟩, ⟨123, true, (61917/200000)⟩, ⟨235, true, (385217/1000000)⟩, ⟨49, true, (182881/500000)⟩, ⟨48, true, (425779/1000000)⟩, ⟨37, true, (349099/1000000)⟩, ⟨347, true, (1093/8000)⟩, ⟨579, true, (115813/1000000)⟩, ⟨237, true, (199217/1000000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨134, false, (851119/1000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 40, 43, 49, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 73, [29, 47], ⟨234, true, (142939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 70, 18, 82, 81, 30, 27], ⟨356, true, (98477/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 71, 19, 83, 34, 37, 65], ⟨367, true, (5149/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [54, 1, 26, 82, 40, 51], ⟨68, false, (334033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 2, 27, 83, 35, 71, 64], ⟨468, true, (243319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 2, 80, 84, 5, 71, 17], ⟨156, true, (193029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 3, 81, 85, 27, 32, 40], ⟨569, true, (71773/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [56, 2, 81, 85, 15, 83], ⟨56, true, (130541/1000000)⟩⟩]
def state42 : List Endpoint := [⟨56, true, (130541/1000000)⟩, ⟨569, true, (71773/500000)⟩, ⟨156, true, (193029/1000000)⟩, ⟨468, true, (243319/1000000)⟩, ⟨68, false, (334033/1000000)⟩, ⟨367, true, (5149/31250)⟩, ⟨356, true, (98477/250000)⟩, ⟨234, true, (142939/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 10, 82, 0, 91, 37, 81], ⟨236, true, (24809/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 63, 15, 29, 92, 38, 82], ⟨237, true, (40277/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [57, 71, 81, 32, 20, 40, 31], ⟨79, true, (180099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 72, 82, 33, 80, 35, 4], ⟨679, true, (69209/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [55, 30, 81, 82, 84, 16], ⟨246, true, (189087/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 31, 82, 83, 12, 81, 40], ⟨346, true, (121197/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 32, 83, 84, 60, 33], ⟨146, false, (538403/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [58, 33, 84, 85, 86, 27, 49], ⟨567, true, (107263/1000000)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (107263/1000000)⟩, ⟨146, false, (538403/1000000)⟩, ⟨346, true, (121197/500000)⟩, ⟨246, true, (189087/1000000)⟩, ⟨679, true, (69209/500000)⟩, ⟨79, true, (180099/1000000)⟩, ⟨237, true, (40277/200000)⟩, ⟨236, true, (24809/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 74, 29, 49, 42, 75, 71], ⟨579, true, (14477/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 73, 80, 50, 45, 89, 20], ⟨127, true, (364573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [59, 74, 81, 51, 9, 5, 87], ⟨267, true, (109697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 75, 82, 52, 83, 44, 37], ⟨167, true, (133069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [58, 4, 17, 85, 100, 12], ⟨57, true, (139783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [59, 5, 18, 86, 58, 69, 17], ⟨78, false, (625277/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 79, 80, 94, 9], ⟨247, true, (76269/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 80, 81, 91, 9], ⟨347, true, (34207/250000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (34207/250000)⟩, ⟨247, true, (76269/500000)⟩, ⟨78, false, (625277/1000000)⟩, ⟨57, true, (139783/1000000)⟩, ⟨167, true, (133069/1000000)⟩, ⟨267, true, (109697/1000000)⟩, ⟨127, true, (364573/1000000)⟩, ⟨579, true, (14477/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [105, 16, 40], ⟨25, true, (354519/1000000)⟩⟩, ⟨.polynomial 50, [106, 100, 6], ⟨27, true, (295697/1000000)⟩⟩, ⟨.polynomial 51, [105, 101, 23], ⟨37, true, (21923/62500)⟩⟩, ⟨.polynomial 52, [104, 6, 88], ⟨45, true, (325783/1000000)⟩⟩, ⟨.polynomial 54, [106, 102, 23], ⟨48, true, (429319/1000000)⟩⟩, ⟨.polynomial 55, [106, 18, 85], ⟨49, true, (366099/1000000)⟩⟩, ⟨.polynomial 56, [20, 101, 95], ⟨235, true, (77477/200000)⟩⟩, ⟨.polynomial 57, [22, 101, 95], ⟨123, true, (62009/200000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (62009/200000)⟩, ⟨235, true, (77477/200000)⟩, ⟨49, true, (366099/1000000)⟩, ⟨48, true, (429319/1000000)⟩, ⟨45, true, (325783/1000000)⟩, ⟨37, true, (21923/62500)⟩, ⟨27, true, (295697/1000000)⟩, ⟨25, true, (354519/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨123, true, (62009/200000)⟩, ⟨235, true, (77477/200000)⟩, ⟨49, true, (366099/1000000)⟩, ⟨48, true, (429319/1000000)⟩, ⟨45, true, (325783/1000000)⟩, ⟨37, true, (21923/62500)⟩, ⟨27, true, (295697/1000000)⟩, ⟨25, true, (354519/1000000)⟩, ⟨347, true, (34207/250000)⟩, ⟨247, true, (76269/500000)⟩, ⟨78, false, (625277/1000000)⟩, ⟨167, true, (133069/1000000)⟩, ⟨127, true, (364573/1000000)⟩, ⟨579, true, (14477/125000)⟩, ⟨567, true, (107263/1000000)⟩, ⟨146, false, (538403/1000000)⟩, ⟨679, true, (69209/500000)⟩, ⟨237, true, (40277/200000)⟩, ⟨236, true, (24809/200000)⟩, ⟨569, true, (71773/500000)⟩, ⟨156, true, (193029/1000000)⟩, ⟨234, true, (142939/1000000)⟩, ⟨15, true, (128481/1000000)⟩, ⟨28, true, (114867/1000000)⟩, ⟨129, true, (332909/1000000)⟩, ⟨89, true, (394317/1000000)⟩, ⟨78, true, (162341/500000)⟩, ⟨14, true, (17383/50000)⟩, ⟨29, true, (4652/15625)⟩, ⟨369, true, (202437/1000000)⟩, ⟨289, true, (123713/500000)⟩, ⟨279, true, (175569/1000000)⟩, ⟨256, true, (65489/500000)⟩, ⟨149, true, (35469/250000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 20, 22, 23, 25, 26, 31, 32, 33, 35, 37, 38, 39, 42, 43, 46, 47, 48, 51, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 74, [9, 31, 53], ⟨249, true, (421107/1000000)⟩⟩, ⟨.polynomial 58, [33, 67, 21], ⟨125, true, (417007/1000000)⟩⟩, ⟨.polynomial 61, [10, 61, 55], ⟨349, true, (80707/250000)⟩⟩, ⟨.polynomial 62, [64, 62, 16], ⟨359, true, (37727/125000)⟩⟩, ⟨.polynomial 63, [59, 58, 15], ⟨146, true, (319069/1000000)⟩⟩, ⟨.polynomial 64, [59, 58, 21], ⟨469, true, (162209/500000)⟩⟩, ⟨.polynomial 2, [10, 76, 80, 78, 52], ⟨56, true, (26109/200000)⟩⟩, ⟨.polynomial 3, [75, 72, 6, 73, 47], ⟨246, true, (94547/500000)⟩⟩]
def state46 : List Endpoint := [⟨246, true, (94547/500000)⟩, ⟨56, true, (26109/200000)⟩, ⟨469, true, (162209/500000)⟩, ⟨146, true, (319069/1000000)⟩, ⟨359, true, (37727/125000)⟩, ⟨349, true, (80707/250000)⟩, ⟨125, true, (417007/1000000)⟩, ⟨249, true, (421107/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 7, [76, 62, 0, 63, 23], ⟨247, true, (152539/1000000)⟩⟩, ⟨.polynomial 9, [85, 61, 31, 5, 47], ⟨59, true, (1481/12500)⟩⟩, ⟨.polynomial 65, [86, 24, 3, 71, 46], ⟨57, true, (17473/125000)⟩⟩, ⟨.polynomial 66, [11, 44, 35, 75, 54], ⟨139, true, (266711/1000000)⟩⟩, ⟨.polynomial 12, [80, 64, 36, 70, 53], ⟨149, true, (141967/1000000)⟩⟩, ⟨.polynomial 16, [79, 15, 78, 40, 37, 87, 63], ⟨169, true, (5883/40000)⟩⟩, ⟨.polynomial 17, [41, 81, 69, 21, 87, 12, 58], ⟨17, true, (161771/1000000)⟩⟩, ⟨.polynomial 67, [89, 39, 9, 93, 17, 81, 58], ⟨69, true, (111827/1000000)⟩⟩]
def state47 : List Endpoint := [⟨69, true, (111827/1000000)⟩, ⟨17, true, (161771/1000000)⟩, ⟨169, true, (5883/40000)⟩, ⟨149, true, (141967/1000000)⟩, ⟨139, true, (266711/1000000)⟩, ⟨57, true, (17473/125000)⟩, ⟨59, true, (1481/12500)⟩, ⟨247, true, (152539/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [78, 81, 68, 34, 12, 82, 53], ⟨256, true, (819/6250)⟩⟩, ⟨.polynomial 78, [69, 34, 5, 84, 13, 29, 55], ⟨279, true, (1761/10000)⟩⟩, ⟨.polynomial 23, [89, 48, 44, 83, 88, 0, 67], ⟨678, true, (17493/125000)⟩⟩, ⟨.polynomial 80, [42, 15, 44, 20, 47, 53, 67], ⟨289, true, (156/625)⟩⟩, ⟨.polynomial 26, [88, 33, 7, 87, 44, 77, 62], ⟨157, true, (2412/15625)⟩⟩, ⟨.polynomial 86, [55, 5, 93, 50, 56, 40, 69], ⟨689, true, (381/2000)⟩⟩, ⟨.polynomial 82, [43, 8, 86, 87, 22, 16, 65], ⟨369, true, (50737/250000)⟩⟩, ⟨.polynomial 88, [100, 16, 6], ⟨25, true, (70917/200000)⟩⟩]
def state48 : List Endpoint := [⟨25, true, (70917/200000)⟩, ⟨369, true, (50737/250000)⟩, ⟨689, true, (381/2000)⟩, ⟨157, true, (2412/15625)⟩, ⟨289, true, (156/625)⟩, ⟨678, true, (17493/125000)⟩, ⟨279, true, (1761/10000)⟩, ⟨256, true, (819/6250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 70, [101, 8, 89], ⟨29, true, (297827/1000000)⟩⟩, ⟨.polynomial 83, [73, 14, 86], ⟨37, false, (127851/200000)⟩⟩, ⟨.polynomial 31, [99, 11, 81], ⟨14, true, (347771/1000000)⟩⟩, ⟨.polynomial 34, [98, 97, 8], ⟨78, true, (40743/125000)⟩⟩, ⟨.polynomial 84, [98, 12, 6], ⟨89, true, (395327/1000000)⟩⟩, ⟨.polynomial 37, [20, 11, 82], ⟨249, true, (421639/1000000)⟩⟩, ⟨.polynomial 39, [96, 95, 16], ⟨129, true, (13323/40000)⟩⟩, ⟨.polynomial 85, [45, 82, 12], ⟨568, true, (340207/1000000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (340207/1000000)⟩, ⟨129, true, (13323/40000)⟩, ⟨249, true, (421639/1000000)⟩, ⟨89, true, (395327/1000000)⟩, ⟨78, true, (40743/125000)⟩, ⟨14, true, (347771/1000000)⟩, ⟨37, false, (127851/200000)⟩, ⟨29, true, (297827/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 87, [38, 42], ⟨28, true, (114961/1000000)⟩⟩, ⟨.polynomial 43, [6, 80], ⟨15, true, (64261/500000)⟩⟩, ⟨.polynomial 73, [35, 78], ⟨234, true, (143743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 100, 19, 112, 111, 36, 31], ⟨356, true, (197207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 101, 20, 113, 41, 53, 95], ⟨367, true, (165589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [85, 1, 30, 112, 72, 82], ⟨68, false, (333519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [86, 2, 31, 113, 41, 101, 94], ⟨468, true, (245113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [13, 2, 110, 114, 5, 101, 18], ⟨156, true, (12067/62500)⟩⟩]
def state50 : List Endpoint := [⟨156, true, (12067/62500)⟩, ⟨468, true, (245113/1000000)⟩, ⟨68, false, (333519/1000000)⟩, ⟨367, true, (165589/1000000)⟩, ⟨356, true, (197207/500000)⟩, ⟨234, true, (143743/1000000)⟩, ⟨15, true, (64261/500000)⟩, ⟨28, true, (114961/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨156, true, (12067/62500)⟩, ⟨468, true, (245113/1000000)⟩, ⟨68, false, (333519/1000000)⟩, ⟨367, true, (165589/1000000)⟩, ⟨234, true, (143743/1000000)⟩, ⟨15, true, (64261/500000)⟩, ⟨28, true, (114961/1000000)⟩, ⟨568, true, (340207/1000000)⟩, ⟨129, true, (13323/40000)⟩, ⟨249, true, (421639/1000000)⟩, ⟨89, true, (395327/1000000)⟩, ⟨78, true, (40743/125000)⟩, ⟨14, true, (347771/1000000)⟩, ⟨37, false, (127851/200000)⟩, ⟨29, true, (297827/1000000)⟩, ⟨25, true, (70917/200000)⟩, ⟨369, true, (50737/250000)⟩, ⟨157, true, (2412/15625)⟩, ⟨289, true, (156/625)⟩, ⟨279, true, (1761/10000)⟩, ⟨256, true, (819/6250)⟩, ⟨169, true, (5883/40000)⟩, ⟨149, true, (141967/1000000)⟩, ⟨57, true, (17473/125000)⟩, ⟨59, true, (1481/12500)⟩, ⟨247, true, (152539/1000000)⟩, ⟨56, true, (26109/200000)⟩, ⟨469, true, (162209/500000)⟩, ⟨146, true, (319069/1000000)⟩, ⟨359, true, (37727/125000)⟩, ⟨349, true, (80707/250000)⟩, ⟨123, true, (62009/200000)⟩, ⟨235, true, (77477/200000)⟩, ⟨49, true, (366099/1000000)⟩, ⟨347, true, (34207/250000)⟩, ⟨579, true, (14477/125000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 48, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [13, 3, 73, 77, 24, 29, 35], ⟨569, true, (28713/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 8, 73, 27, 82, 33, 72], ⟨236, true, (4971/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 55, 13, 25, 83, 34, 73], ⟨237, true, (101307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [49, 62, 72, 28, 17, 36, 27], ⟨79, true, (36039/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [50, 63, 73, 29, 71, 31, 3], ⟨679, true, (138437/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [47, 26, 72, 73, 75, 14], ⟨246, true, (37837/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [48, 27, 73, 74, 10, 72, 36], ⟨346, true, (242959/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [49, 28, 74, 75, 52, 29], ⟨146, false, (538387/1000000)⟩⟩]
def state51 : List Endpoint := [⟨146, false, (538387/1000000)⟩, ⟨346, true, (242959/1000000)⟩, ⟨246, true, (37837/200000)⟩, ⟨679, true, (138437/1000000)⟩, ⟨79, true, (36039/200000)⟩, ⟨237, true, (101307/500000)⟩, ⟨236, true, (4971/40000)⟩, ⟨569, true, (28713/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [50, 29, 75, 76, 77, 25, 43], ⟨567, true, (4291/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 64, 70, 43, 40, 79, 17], ⟨127, true, (182461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [51, 65, 71, 44, 8, 4, 77], ⟨267, true, (5487/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 66, 72, 45, 73, 39, 32], ⟨167, true, (6657/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [50, 3, 15, 75, 90, 38], ⟨57, true, (139797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [51, 4, 16, 76, 50, 60, 15], ⟨78, false, (625181/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 70, 71, 84, 8], ⟨247, true, (152559/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 3, 71, 72, 81, 8], ⟨347, true, (13693/100000)⟩⟩]
def state52 : List Endpoint := [⟨347, true, (13693/100000)⟩, ⟨247, true, (152559/1000000)⟩, ⟨78, false, (625181/1000000)⟩, ⟨57, true, (139797/1000000)⟩, ⟨167, true, (6657/50000)⟩, ⟨267, true, (5487/50000)⟩, ⟨127, true, (182461/500000)⟩, ⟨567, true, (4291/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [95, 89, 5], ⟨27, true, (14787/50000)⟩⟩, ⟨.polynomial 89, [67, 4, 80], ⟨37, false, (319621/500000)⟩⟩, ⟨.polynomial 51, [95, 91, 21], ⟨37, true, (351589/1000000)⟩⟩, ⟨.polynomial 52, [94, 6, 78], ⟨45, true, (325797/1000000)⟩⟩, ⟨.polynomial 54, [96, 92, 21], ⟨48, true, (431113/1000000)⟩⟩, ⟨.polynomial 55, [96, 17, 76], ⟨49, true, (73239/200000)⟩⟩, ⟨.polynomial 56, [19, 91, 85], ⟨235, true, (194307/500000)⟩⟩, ⟨.polynomial 57, [21, 91, 85], ⟨123, true, (12411/40000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (12411/40000)⟩, ⟨235, true, (194307/500000)⟩, ⟨49, true, (73239/200000)⟩, ⟨48, true, (431113/1000000)⟩, ⟨45, true, (325797/1000000)⟩, ⟨37, true, (351589/1000000)⟩, ⟨37, false, (319621/500000)⟩, ⟨27, true, (14787/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [9, 43, 79], ⟨249, true, (421659/1000000)⟩⟩, ⟨.polynomial 58, [45, 93, 25], ⟨125, true, (52139/125000)⟩⟩, ⟨.polynomial 61, [10, 87, 81], ⟨349, true, (32293/100000)⟩⟩, ⟨.polynomial 63, [84, 83, 15], ⟨146, true, (15957/50000)⟩⟩, ⟨.polynomial 64, [84, 83, 23], ⟨469, true, (324437/1000000)⟩⟩, ⟨.polynomial 2, [9, 101, 105, 103, 77], ⟨56, true, (130547/1000000)⟩⟩, ⟨.polynomial 3, [100, 97, 5, 98, 72], ⟨246, true, (47297/250000)⟩⟩, ⟨.polynomial 7, [101, 87, 0, 88, 23], ⟨247, true, (1907/12500)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (1907/12500)⟩, ⟨246, true, (47297/250000)⟩, ⟨56, true, (130547/1000000)⟩, ⟨469, true, (324437/1000000)⟩, ⟨146, true, (15957/50000)⟩, ⟨349, true, (32293/100000)⟩, ⟨125, true, (52139/125000)⟩, ⟨249, true, (421659/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨247, true, (1907/12500)⟩, ⟨56, true, (130547/1000000)⟩, ⟨469, true, (324437/1000000)⟩, ⟨146, true, (15957/50000)⟩, ⟨349, true, (32293/100000)⟩, ⟨125, true, (52139/125000)⟩, ⟨123, true, (12411/40000)⟩, ⟨235, true, (194307/500000)⟩, ⟨49, true, (73239/200000)⟩, ⟨48, true, (431113/1000000)⟩, ⟨37, true, (351589/1000000)⟩, ⟨37, false, (319621/500000)⟩, ⟨27, true, (14787/50000)⟩, ⟨347, true, (13693/100000)⟩, ⟨78, false, (625181/1000000)⟩, ⟨57, true, (139797/1000000)⟩, ⟨127, true, (182461/500000)⟩, ⟨567, true, (4291/40000)⟩, ⟨237, true, (101307/500000)⟩, ⟨236, true, (4971/40000)⟩, ⟨569, true, (28713/200000)⟩, ⟨234, true, (143743/1000000)⟩, ⟨15, true, (64261/500000)⟩, ⟨28, true, (114961/1000000)⟩, ⟨129, true, (13323/40000)⟩, ⟨89, true, (395327/1000000)⟩, ⟨78, true, (40743/125000)⟩, ⟨14, true, (347771/1000000)⟩, ⟨29, true, (297827/1000000)⟩, ⟨25, true, (70917/200000)⟩, ⟨369, true, (50737/250000)⟩, ⟨289, true, (156/625)⟩, ⟨149, true, (141967/1000000)⟩, ⟨359, true, (37727/125000)⟩, ⟨579, true, (14477/125000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 29, 30, 31, 36, 37, 38, 40, 42, 43, 44, 46, 47, 48, 50, 54, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 9, [77, 53, 22, 33, 39], ⟨59, true, (59247/500000)⟩⟩, ⟨.polynomial 66, [7, 33, 25, 66, 45], ⟨139, true, (26689/100000)⟩⟩, ⟨.polynomial 12, [71, 55, 26, 61, 44], ⟨149, true, (141997/1000000)⟩⟩, ⟨.polynomial 16, [70, 11, 69, 30, 27, 78, 54], ⟨169, true, (18391/125000)⟩⟩, ⟨.polynomial 17, [31, 72, 60, 33, 78, 9, 49], ⟨17, true, (161811/1000000)⟩⟩, ⟨.polynomial 67, [80, 29, 7, 84, 13, 72, 49], ⟨69, true, (55929/500000)⟩⟩, ⟨.polynomial 20, [69, 72, 59, 25, 39, 73, 44], ⟨256, true, (131071/1000000)⟩⟩, ⟨.polynomial 78, [60, 25, 5, 75, 40, 23, 46], ⟨279, true, (176371/1000000)⟩⟩]
def state55 : List Endpoint := [⟨279, true, (176371/1000000)⟩, ⟨256, true, (131071/1000000)⟩, ⟨69, true, (55929/500000)⟩, ⟨17, true, (161811/1000000)⟩, ⟨169, true, (18391/125000)⟩, ⟨149, true, (141997/1000000)⟩, ⟨139, true, (26689/100000)⟩, ⟨59, true, (59247/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 23, [80, 39, 34, 74, 79, 0, 58], ⟨678, true, (140637/1000000)⟩⟩, ⟨.polynomial 80, [32, 42, 34, 16, 37, 44, 58], ⟨289, true, (5013/20000)⟩⟩, ⟨.polynomial 26, [79, 44, 7, 78, 34, 68, 53], ⟨157, true, (154391/1000000)⟩⟩, ⟨.polynomial 86, [46, 5, 84, 41, 47, 31, 60], ⟨689, true, (190913/1000000)⟩⟩, ⟨.polynomial 82, [33, 8, 77, 78, 18, 14, 56], ⟨369, true, (203191/1000000)⟩⟩, ⟨.polynomial 88, [91, 14, 6], ⟨25, true, (177309/500000)⟩⟩, ⟨.polynomial 70, [92, 8, 80], ⟨29, true, (148929/500000)⟩⟩, ⟨.polynomial 31, [89, 10, 71], ⟨14, true, (347811/1000000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (347811/1000000)⟩, ⟨29, true, (148929/500000)⟩, ⟨25, true, (177309/500000)⟩, ⟨369, true, (203191/1000000)⟩, ⟨689, true, (190913/1000000)⟩, ⟨157, true, (154391/1000000)⟩, ⟨289, true, (5013/20000)⟩, ⟨678, true, (140637/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [88, 87, 7], ⟨78, true, (326637/1000000)⟩⟩, ⟨.polynomial 84, [88, 11, 5], ⟨89, true, (395771/1000000)⟩⟩, ⟨.polynomial 37, [18, 10, 72], ⟨249, true, (421931/1000000)⟩⟩, ⟨.polynomial 39, [86, 85, 15], ⟨129, true, (41641/125000)⟩⟩, ⟨.polynomial 85, [37, 72, 11], ⟨568, true, (21307/62500)⟩⟩, ⟨.polynomial 87, [33, 35], ⟨28, true, (23001/200000)⟩⟩, ⟨.polynomial 43, [6, 70], ⟨15, true, (128537/1000000)⟩⟩, ⟨.polynomial 73, [30, 68], ⟨234, true, (144199/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (144199/1000000)⟩, ⟨15, true, (128537/1000000)⟩, ⟨28, true, (23001/200000)⟩, ⟨568, true, (21307/62500)⟩, ⟨129, true, (41641/125000)⟩, ⟨249, true, (421931/1000000)⟩, ⟨89, true, (395771/1000000)⟩, ⟨78, true, (326637/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 90, 18, 102, 101, 31, 57], ⟨356, true, (49337/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [75, 91, 19, 103, 35, 43, 85], ⟨367, true, (6641/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [75, 1, 27, 102, 62, 72], ⟨68, false, (166617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 2, 28, 103, 36, 91, 84], ⟨468, true, (123017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [39, 2, 100, 104, 5, 91, 17], ⟨156, true, (193087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [40, 3, 101, 105, 28, 62, 63], ⟨569, true, (143571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 9, 101, 31, 110, 37, 100], ⟨236, true, (62203/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 83, 14, 46, 111, 38, 101], ⟨237, true, (101653/500000)⟩⟩]
def state58 : List Endpoint := [⟨237, true, (101653/500000)⟩, ⟨236, true, (62203/500000)⟩, ⟨569, true, (143571/1000000)⟩, ⟨156, true, (193087/1000000)⟩, ⟨468, true, (123017/500000)⟩, ⟨68, false, (166617/500000)⟩, ⟨367, true, (6641/40000)⟩, ⟨356, true, (49337/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨237, true, (101653/500000)⟩, ⟨236, true, (62203/500000)⟩, ⟨569, true, (143571/1000000)⟩, ⟨156, true, (193087/1000000)⟩, ⟨468, true, (123017/500000)⟩, ⟨68, false, (166617/500000)⟩, ⟨367, true, (6641/40000)⟩, ⟨234, true, (144199/1000000)⟩, ⟨15, true, (128537/1000000)⟩, ⟨28, true, (23001/200000)⟩, ⟨129, true, (41641/125000)⟩, ⟨249, true, (421931/1000000)⟩, ⟨89, true, (395771/1000000)⟩, ⟨78, true, (326637/1000000)⟩, ⟨14, true, (347811/1000000)⟩, ⟨29, true, (148929/500000)⟩, ⟨25, true, (177309/500000)⟩, ⟨369, true, (203191/1000000)⟩, ⟨157, true, (154391/1000000)⟩, ⟨289, true, (5013/20000)⟩, ⟨279, true, (176371/1000000)⟩, ⟨256, true, (131071/1000000)⟩, ⟨169, true, (18391/125000)⟩, ⟨149, true, (141997/1000000)⟩, ⟨59, true, (59247/500000)⟩, ⟨247, true, (1907/12500)⟩, ⟨56, true, (130547/1000000)⟩, ⟨469, true, (324437/1000000)⟩, ⟨146, true, (15957/50000)⟩, ⟨349, true, (32293/100000)⟩, ⟨123, true, (12411/40000)⟩, ⟨49, true, (73239/200000)⟩, ⟨347, true, (13693/100000)⟩, ⟨359, true, (37727/125000)⟩, ⟨579, true, (14477/125000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨48, false, (90811/125000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [45, 58, 68, 25, 15, 31, 24], ⟨79, true, (180223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [46, 59, 69, 26, 67, 28, 3], ⟨679, true, (138443/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [43, 24, 68, 69, 71, 13], ⟨246, true, (94617/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 25, 69, 70, 10, 68, 32], ⟨346, true, (121639/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 26, 70, 71, 48, 27], ⟨146, false, (269191/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 27, 71, 72, 73, 23, 39], ⟨567, true, (107279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [46, 60, 66, 38, 36, 75, 16], ⟨127, true, (365091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [47, 61, 67, 39, 8, 4, 73], ⟨267, true, (109763/1000000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (109763/1000000)⟩, ⟨127, true, (365091/1000000)⟩, ⟨567, true, (107279/1000000)⟩, ⟨146, false, (269191/500000)⟩, ⟨346, true, (121639/500000)⟩, ⟨246, true, (94617/500000)⟩, ⟨679, true, (138443/1000000)⟩, ⟨79, true, (180223/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 62, 68, 40, 69, 36, 30], ⟨167, true, (133167/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [46, 3, 15, 71, 86, 35], ⟨57, true, (69901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [47, 4, 16, 72, 46, 56, 15], ⟨78, false, (156283/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 66, 67, 80, 8], ⟨247, true, (152569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 3, 67, 68, 77, 8], ⟨347, true, (68493/500000)⟩⟩, ⟨.polynomial 50, [91, 85, 5], ⟨27, true, (295763/1000000)⟩⟩, ⟨.polynomial 89, [63, 4, 76], ⟨37, false, (639237/1000000)⟩⟩, ⟨.polynomial 51, [91, 87, 21], ⟨37, true, (14081/40000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (14081/40000)⟩, ⟨37, false, (639237/1000000)⟩, ⟨27, true, (295763/1000000)⟩, ⟨347, true, (68493/500000)⟩, ⟨247, true, (152569/1000000)⟩, ⟨78, false, (156283/250000)⟩, ⟨57, true, (69901/500000)⟩, ⟨167, true, (133167/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 52, [90, 6, 74], ⟨45, true, (162901/500000)⟩⟩, ⟨.polynomial 54, [92, 88, 21], ⟨48, true, (216017/500000)⟩⟩, ⟨.polynomial 55, [92, 17, 72], ⟨49, true, (366223/1000000)⟩⟩, ⟨.polynomial 56, [19, 87, 81], ⟨235, true, (194653/500000)⟩⟩, ⟨.polynomial 57, [21, 87, 81], ⟨123, true, (155203/500000)⟩⟩, ⟨.polynomial 74, [9, 41, 75], ⟨249, true, (21097/50000)⟩⟩, ⟨.polynomial 58, [43, 89, 25], ⟨125, true, (208579/500000)⟩⟩, ⟨.polynomial 61, [10, 83, 77], ⟨349, true, (161493/500000)⟩⟩]
def state61 : List Endpoint := [⟨349, true, (161493/500000)⟩, ⟨125, true, (208579/500000)⟩, ⟨249, true, (21097/50000)⟩, ⟨123, true, (155203/500000)⟩, ⟨235, true, (194653/500000)⟩, ⟨49, true, (366223/1000000)⟩, ⟨48, true, (216017/500000)⟩, ⟨45, true, (162901/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 63, [80, 79, 15], ⟨146, true, (319167/1000000)⟩⟩, ⟨.polynomial 64, [80, 79, 23], ⟨469, true, (324443/1000000)⟩⟩, ⟨.polynomial 2, [9, 97, 101, 99, 73], ⟨56, true, (32637/250000)⟩⟩, ⟨.polynomial 3, [96, 93, 5, 94, 68], ⟨246, true, (47309/250000)⟩⟩, ⟨.polynomial 7, [97, 83, 0, 84, 23], ⟨247, true, (15257/100000)⟩⟩, ⟨.polynomial 9, [106, 82, 37, 62, 68], ⟨59, true, (118499/1000000)⟩⟩, ⟨.polynomial 66, [9, 53, 40, 95, 74], ⟨139, true, (266957/1000000)⟩⟩, ⟨.polynomial 12, [100, 84, 41, 90, 73], ⟨149, true, (142007/1000000)⟩⟩]
def state62 : List Endpoint := [⟨149, true, (142007/1000000)⟩, ⟨139, true, (266957/1000000)⟩, ⟨59, true, (118499/1000000)⟩, ⟨247, true, (15257/100000)⟩, ⟨246, true, (47309/250000)⟩, ⟨56, true, (32637/250000)⟩, ⟨469, true, (324443/1000000)⟩, ⟨146, true, (319167/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨149, true, (142007/1000000)⟩, ⟨139, true, (266957/1000000)⟩, ⟨59, true, (118499/1000000)⟩, ⟨247, true, (15257/100000)⟩, ⟨56, true, (32637/250000)⟩, ⟨469, true, (324443/1000000)⟩, ⟨146, true, (319167/1000000)⟩, ⟨349, true, (161493/500000)⟩, ⟨125, true, (208579/500000)⟩, ⟨123, true, (155203/500000)⟩, ⟨235, true, (194653/500000)⟩, ⟨49, true, (366223/1000000)⟩, ⟨48, true, (216017/500000)⟩, ⟨37, true, (14081/40000)⟩, ⟨37, false, (639237/1000000)⟩, ⟨27, true, (295763/1000000)⟩, ⟨347, true, (68493/500000)⟩, ⟨78, false, (156283/250000)⟩, ⟨57, true, (69901/500000)⟩, ⟨127, true, (365091/1000000)⟩, ⟨567, true, (107279/1000000)⟩, ⟨237, true, (101653/500000)⟩, ⟨236, true, (62203/500000)⟩, ⟨569, true, (143571/1000000)⟩, ⟨28, true, (23001/200000)⟩, ⟨129, true, (41641/125000)⟩, ⟨89, true, (395771/1000000)⟩, ⟨78, true, (326637/1000000)⟩, ⟨14, true, (347811/1000000)⟩, ⟨29, true, (148929/500000)⟩, ⟨25, true, (177309/500000)⟩, ⟨369, true, (203191/1000000)⟩, ⟨289, true, (5013/20000)⟩, ⟨359, true, (37727/125000)⟩, ⟨579, true, (14477/125000)⟩, ⟨358, true, (10157/100000)⟩, ⟨38, true, (49721/500000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 25, 26, 32, 33, 34, 41, 42, 44, 45, 46, 47, 48, 49, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 16, [66, 11, 65, 28, 25, 74, 50], ⟨169, true, (29429/200000)⟩⟩, ⟨.polynomial 17, [29, 68, 56, 31, 74, 9, 46], ⟨17, true, (161829/1000000)⟩⟩, ⟨.polynomial 67, [76, 27, 7, 80, 13, 68, 46], ⟨69, true, (111867/1000000)⟩⟩, ⟨.polynomial 20, [65, 68, 55, 25, 36, 69, 41], ⟨256, true, (131089/1000000)⟩⟩, ⟨.polynomial 78, [56, 25, 5, 71, 37, 23, 43], ⟨279, true, (176511/1000000)⟩⟩, ⟨.polynomial 23, [76, 37, 32, 70, 75, 0, 54], ⟨678, true, (14099/100000)⟩⟩, ⟨.polynomial 80, [30, 39, 32, 16, 35, 41, 54], ⟨289, true, (251181/1000000)⟩⟩, ⟨.polynomial 26, [75, 41, 7, 74, 32, 64, 50], ⟨157, true, (77199/500000)⟩⟩]
def state63 : List Endpoint := [⟨157, true, (77199/500000)⟩, ⟨289, true, (251181/1000000)⟩, ⟨678, true, (14099/100000)⟩, ⟨279, true, (176511/1000000)⟩, ⟨256, true, (131089/1000000)⟩, ⟨69, true, (111867/1000000)⟩, ⟨17, true, (161829/1000000)⟩, ⟨169, true, (29429/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 86, [43, 5, 80, 39, 44, 31, 56], ⟨689, true, (47777/250000)⟩⟩, ⟨.polynomial 88, [86, 13, 5], ⟨25, true, (354637/1000000)⟩⟩, ⟨.polynomial 70, [87, 7, 75], ⟨29, true, (297867/1000000)⟩⟩, ⟨.polynomial 31, [84, 9, 66], ⟨14, true, (347829/1000000)⟩⟩, ⟨.polynomial 34, [83, 82, 6], ⟨78, true, (32699/100000)⟩⟩, ⟨.polynomial 84, [83, 10, 4], ⟨89, true, (15839/40000)⟩⟩, ⟨.polynomial 37, [17, 9, 67], ⟨249, true, (422081/1000000)⟩⟩, ⟨.polynomial 39, [81, 80, 14], ⟨129, true, (66629/200000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (66629/200000)⟩, ⟨249, true, (422081/1000000)⟩, ⟨89, true, (15839/40000)⟩, ⟨78, true, (32699/100000)⟩, ⟨14, true, (347829/1000000)⟩, ⟨29, true, (297867/1000000)⟩, ⟨25, true, (354637/1000000)⟩, ⟨689, true, (47777/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 85, [36, 67, 10], ⟨568, true, (341269/1000000)⟩⟩, ⟨.polynomial 87, [32, 34], ⟨28, true, (28757/250000)⟩⟩, ⟨.polynomial 43, [6, 65], ⟨15, true, (4017/31250)⟩⟩, ⟨.polynomial 73, [29, 64], ⟨234, true, (18057/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 85, 17, 97, 96, 30, 53], ⟨356, true, (394853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [70, 86, 18, 98, 34, 42, 80], ⟨367, true, (33253/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 1, 26, 97, 34, 85, 78], ⟨468, true, (15407/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [37, 1, 94, 98, 4, 85, 15], ⟨156, true, (193093/1000000)⟩⟩]
def state65 : List Endpoint := [⟨156, true, (193093/1000000)⟩, ⟨468, true, (15407/62500)⟩, ⟨367, true, (33253/200000)⟩, ⟨356, true, (394853/1000000)⟩, ⟨234, true, (18057/125000)⟩, ⟨15, true, (4017/31250)⟩, ⟨28, true, (28757/250000)⟩, ⟨568, true, (341269/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [38, 2, 95, 99, 26, 57, 58], ⟨569, true, (71787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 8, 95, 29, 104, 35, 94], ⟨236, true, (124479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 77, 13, 44, 105, 36, 95], ⟨237, true, (203683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [72, 84, 94, 30, 16, 38, 29], ⟨79, true, (22529/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [73, 85, 95, 31, 93, 33, 3], ⟨679, true, (69223/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 28, 94, 95, 97, 14], ⟨246, true, (9463/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [71, 29, 95, 96, 10, 94, 37], ⟨346, true, (243457/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [72, 30, 96, 97, 75, 31], ⟨146, false, (538381/1000000)⟩⟩]
def state66 : List Endpoint := [⟨146, false, (538381/1000000)⟩, ⟨346, true, (243457/1000000)⟩, ⟨246, true, (9463/50000)⟩, ⟨679, true, (69223/500000)⟩, ⟨79, true, (22529/125000)⟩, ⟨237, true, (203683/1000000)⟩, ⟨236, true, (124479/1000000)⟩, ⟨569, true, (71787/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨146, false, (538381/1000000)⟩, ⟨346, true, (243457/1000000)⟩, ⟨246, true, (9463/50000)⟩, ⟨679, true, (69223/500000)⟩, ⟨79, true, (22529/125000)⟩, ⟨237, true, (203683/1000000)⟩, ⟨236, true, (124479/1000000)⟩, ⟨156, true, (193093/1000000)⟩, ⟨468, true, (15407/62500)⟩, ⟨367, true, (33253/200000)⟩, ⟨15, true, (4017/31250)⟩, ⟨28, true, (28757/250000)⟩, ⟨129, true, (66629/200000)⟩, ⟨89, true, (15839/40000)⟩, ⟨78, true, (32699/100000)⟩, ⟨14, true, (347829/1000000)⟩, ⟨29, true, (297867/1000000)⟩, ⟨25, true, (354637/1000000)⟩, ⟨157, true, (77199/500000)⟩, ⟨289, true, (251181/1000000)⟩, ⟨256, true, (131089/1000000)⟩, ⟨169, true, (29429/200000)⟩, ⟨149, true, (142007/1000000)⟩, ⟨56, true, (32637/250000)⟩, ⟨146, true, (319167/1000000)⟩, ⟨123, true, (155203/500000)⟩, ⟨347, true, (68493/500000)⟩, ⟨359, true, (37727/125000)⟩, ⟨579, true, (14477/125000)⟩, ⟨358, true, (10157/100000)⟩, ⟨356, false, (9678/15625)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨125, false, (200937119087/250000000000)⟩, ⟨249, false, (6454134101/8000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148881/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 28, 31, 32, 36, 38, 41, 48, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [34, 21, 58, 59, 60, 18, 28], ⟨567, true, (1341/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [34, 47, 53, 27, 26, 62, 13], ⟨127, true, (5706/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [35, 48, 54, 28, 55, 26, 23], ⟨167, true, (66589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [33, 2, 12, 57, 72, 26], ⟨57, true, (139803/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 1, 51, 52, 65, 6], ⟨247, true, (76287/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 2, 52, 53, 62, 6], ⟨347, true, (68509/500000)⟩⟩, ⟨.polynomial 89, [47, 2, 60], ⟨37, false, (159809/250000)⟩⟩, ⟨.polynomial 51, [75, 71, 16], ⟨37, true, (70453/200000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (70453/200000)⟩, ⟨37, false, (159809/250000)⟩, ⟨347, true, (68509/500000)⟩, ⟨247, true, (76287/500000)⟩, ⟨57, true, (139803/1000000)⟩, ⟨167, true, (66589/500000)⟩, ⟨127, true, (5706/15625)⟩, ⟨567, true, (1341/12500)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [75, 71, 16], ⟨48, true, (6758/15625)⟩⟩, ⟨.polynomial 55, [75, 13, 55], ⟨49, true, (45779/125000)⟩⟩, ⟨.polynomial 56, [15, 70, 64], ⟨235, true, (389683/1000000)⟩⟩, ⟨.polynomial 57, [17, 70, 64], ⟨123, true, (310479/1000000)⟩⟩, ⟨.polynomial 58, [32, 71, 19], ⟨125, true, (208591/500000)⟩⟩, ⟨.polynomial 61, [7, 65, 59], ⟨349, true, (161509/500000)⟩⟩, ⟨.polynomial 63, [62, 61, 11], ⟨146, true, (159589/500000)⟩⟩, ⟨.polynomial 64, [62, 61, 18], ⟨469, true, (162223/500000)⟩⟩]
def state68 : List Endpoint := [⟨469, true, (162223/500000)⟩, ⟨146, true, (159589/500000)⟩, ⟨349, true, (161509/500000)⟩, ⟨125, true, (208591/500000)⟩, ⟨123, true, (310479/1000000)⟩, ⟨235, true, (389683/1000000)⟩, ⟨49, true, (45779/125000)⟩, ⟨48, true, (6758/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 9, [85, 61, 26, 43, 48], ⟨59, true, (59251/500000)⟩⟩, ⟨.polynomial 66, [5, 39, 29, 74, 54], ⟨139, true, (33373/125000)⟩⟩, ⟨.polynomial 12, [79, 63, 30, 69, 53], ⟨149, true, (14201/100000)⟩⟩, ⟨.polynomial 16, [78, 9, 77, 34, 31, 86, 62], ⟨169, true, (147151/1000000)⟩⟩, ⟨.polynomial 17, [35, 80, 68, 37, 86, 7, 58], ⟨17, true, (161837/1000000)⟩⟩, ⟨.polynomial 67, [88, 33, 5, 92, 11, 80, 58], ⟨69, true, (111871/1000000)⟩⟩, ⟨.polynomial 20, [77, 80, 67, 28, 49, 81, 53], ⟨256, true, (131099/1000000)⟩⟩, ⟨.polynomial 78, [68, 28, 5, 83, 50, 21, 55], ⟨279, true, (88293/500000)⟩⟩]
def state69 : List Endpoint := [⟨279, true, (88293/500000)⟩, ⟨256, true, (131099/1000000)⟩, ⟨69, true, (111871/1000000)⟩, ⟨17, true, (161837/1000000)⟩, ⟨169, true, (147151/1000000)⟩, ⟨149, true, (14201/100000)⟩, ⟨139, true, (33373/125000)⟩, ⟨59, true, (59251/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 23, [88, 43, 38, 82, 87, 0, 66], ⟨678, true, (141169/1000000)⟩⟩, ⟨.polynomial 80, [36, 52, 38, 14, 41, 54, 66], ⟨289, true, (62863/250000)⟩⟩, ⟨.polynomial 26, [87, 54, 7, 86, 38, 76, 62], ⟨157, true, (154401/1000000)⟩⟩, ⟨.polynomial 88, [97, 50, 4], ⟨25, true, (354647/1000000)⟩⟩, ⟨.polynomial 70, [98, 6, 86], ⟨29, true, (297871/1000000)⟩⟩, ⟨.polynomial 31, [95, 8, 77], ⟨14, true, (347837/1000000)⟩⟩, ⟨.polynomial 34, [94, 93, 5], ⟨78, true, (327169/1000000)⟩⟩, ⟨.polynomial 39, [90, 89, 11], ⟨129, true, (333151/1000000)⟩⟩]
def state70 : List Endpoint := [⟨129, true, (333151/1000000)⟩, ⟨78, true, (327169/1000000)⟩, ⟨14, true, (347837/1000000)⟩, ⟨29, true, (297871/1000000)⟩, ⟨25, true, (354647/1000000)⟩, ⟨157, true, (154401/1000000)⟩, ⟨289, true, (62863/250000)⟩, ⟨678, true, (141169/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨129, true, (333151/1000000)⟩, ⟨78, true, (327169/1000000)⟩, ⟨14, true, (347837/1000000)⟩, ⟨29, true, (297871/1000000)⟩, ⟨25, true, (354647/1000000)⟩, ⟨157, true, (154401/1000000)⟩, ⟨289, true, (62863/250000)⟩, ⟨678, true, (141169/1000000)⟩, ⟨256, true, (131099/1000000)⟩, ⟨69, true, (111871/1000000)⟩, ⟨169, true, (147151/1000000)⟩, ⟨149, true, (14201/100000)⟩, ⟨59, true, (59251/500000)⟩, ⟨146, true, (159589/500000)⟩, ⟨349, true, (161509/500000)⟩, ⟨123, true, (310479/1000000)⟩, ⟨235, true, (389683/1000000)⟩, ⟨49, true, (45779/125000)⟩, ⟨48, true, (6758/15625)⟩, ⟨37, true, (70453/200000)⟩, ⟨37, false, (159809/250000)⟩, ⟨347, true, (68509/500000)⟩, ⟨247, true, (76287/500000)⟩, ⟨57, true, (139803/1000000)⟩, ⟨567, true, (1341/12500)⟩, ⟨237, true, (203683/1000000)⟩, ⟨56, true, (32637/250000)⟩, ⟨359, true, (37727/125000)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨129, false, (54842809649/100000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨58, false, (875369/1000000)⟩, ⟨45, false, (322469311/500000000)⟩, ⟨35, false, (872039/1000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4371/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 37, 55, 59, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 85, [24, 38, 7], ⟨568, true, (341449/1000000)⟩⟩, ⟨.polynomial 43, [3, 35], ⟨15, true, (128547/1000000)⟩⟩, ⟨.polynomial 73, [18, 34], ⟨234, true, (36149/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [39, 54, 12, 66, 65, 19, 30], ⟨356, true, (394939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [40, 55, 13, 67, 23, 29, 49], ⟨367, true, (33279/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 1, 31, 66, 23, 54, 48], ⟨468, true, (123381/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [26, 1, 63, 67, 4, 54, 11], ⟨156, true, (24137/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [40, 6, 63, 33, 72, 23, 62], ⟨236, true, (124519/1000000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (124519/1000000)⟩, ⟨156, true, (24137/125000)⟩, ⟨468, true, (123381/500000)⟩, ⟨367, true, (33279/200000)⟩, ⟨356, true, (394939/1000000)⟩, ⟨234, true, (36149/250000)⟩, ⟨15, true, (128547/1000000)⟩, ⟨568, true, (341449/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [41, 46, 9, 31, 73, 24, 63], ⟨237, true, (40777/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [41, 53, 62, 31, 12, 26, 21], ⟨79, true, (45059/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [40, 20, 61, 62, 7, 60, 24], ⟨346, true, (48711/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [41, 21, 62, 63, 42, 22], ⟨146, false, (26919/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [41, 52, 57, 33, 27, 66, 12], ⟨127, true, (91309/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 53, 58, 34, 59, 26, 23], ⟨167, true, (133183/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 0, 55, 56, 64, 3], ⟨347, true, (27407/200000)⟩⟩, ⟨.polynomial 54, [75, 71, 9], ⟨48, true, (216381/500000)⟩⟩]
def state72 : List Endpoint := [⟨48, true, (216381/500000)⟩, ⟨347, true, (27407/200000)⟩, ⟨167, true, (133183/1000000)⟩, ⟨127, true, (91309/250000)⟩, ⟨146, false, (26919/50000)⟩, ⟨346, true, (48711/200000)⟩, ⟨79, true, (45059/250000)⟩, ⟨237, true, (40777/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨48, true, (216381/500000)⟩, ⟨347, true, (27407/200000)⟩, ⟨167, true, (133183/1000000)⟩, ⟨127, true, (91309/250000)⟩, ⟨79, true, (45059/250000)⟩, ⟨237, true, (40777/200000)⟩, ⟨236, true, (124519/1000000)⟩, ⟨156, true, (24137/125000)⟩, ⟨129, true, (333151/1000000)⟩, ⟨78, true, (327169/1000000)⟩, ⟨14, true, (347837/1000000)⟩, ⟨25, true, (354647/1000000)⟩, ⟨289, true, (62863/250000)⟩, ⟨256, true, (131099/1000000)⟩, ⟨149, true, (14201/100000)⟩, ⟨359, true, (37727/125000)⟩, ⟨135, false, (872039/1000000)⟩, ⟨349, false, (708103623167/1000000000000)⟩, ⟨124, false, (851119/1000000)⟩, ⟨245, false, (2573617849/4000000000)⟩, ⟨29, false, (6215259889/12500000000)⟩, ⟨24, false, (661837169509/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10994935447/20000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 6, 7, 8, 9, 16, 17, 18, 20, 22, 24, 27, 43, 44, 45, 47, 48, 52, 53, 55, 56, 57, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 80, 81] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [39, 4, 23], ⟨49, true, (91559/250000)⟩⟩, ⟨.polynomial 57, [7, 33, 28], ⟨123, true, (310519/1000000)⟩⟩, ⟨.polynomial 58, [15, 34, 9], ⟨125, true, (83439/200000)⟩⟩, ⟨.polynomial 63, [28, 27, 5], ⟨146, true, (319183/1000000)⟩⟩, ⟨.polynomial 66, [2, 18, 12, 34, 22], ⟨139, true, (66749/250000)⟩⟩, ⟨.polynomial 16, [37, 4, 36, 15, 13, 45, 26], ⟨169, true, (147153/1000000)⟩⟩, ⟨.polynomial 17, [16, 39, 31, 17, 45, 3, 25], ⟨17, true, (80921/500000)⟩⟩, ⟨.polynomial 78, [29, 12, 2, 40, 22, 10, 23], ⟨279, true, (176627/1000000)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (176627/1000000)⟩, ⟨17, true, (80921/500000)⟩, ⟨169, true, (147153/1000000)⟩, ⟨139, true, (66749/250000)⟩, ⟨146, true, (319183/1000000)⟩, ⟨125, true, (83439/200000)⟩, ⟨123, true, (310519/1000000)⟩, ⟨49, true, (91559/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 23, [45, 20, 17, 39, 44, 0, 28], ⟨678, true, (141261/1000000)⟩⟩, ⟨.polynomial 31, [48, 2, 34], ⟨14, true, (173921/500000)⟩⟩, ⟨.polynomial 34, [47, 46, 1], ⟨78, true, (327261/1000000)⟩⟩, ⟨.polynomial 39, [43, 42, 5], ⟨129, true, (333153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [29, 35, 38, 13, 10, 46, 0], ⟨127, true, (22829/62500)⟩⟩]
def state74 : List Endpoint := [⟨127, true, (22829/62500)⟩, ⟨129, true, (333153/1000000)⟩, ⟨78, true, (327261/1000000)⟩, ⟨14, true, (173921/500000)⟩, ⟨678, true, (141261/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-216381/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-173921/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-333153/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-37727/125000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-327261/1000000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-22829/62500),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-319183/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[6]), (-1,[1])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (216381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((216381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (173921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((173921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (333153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((333153/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (37727/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((37727/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨78, true, (327261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((327261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (22829/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((22829/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (319183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((319183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((125657/1000000),(493483/1000000)), ((130243/1000000),(12259/31250)), ((279133/500000),(34791/40000)), ((279133/500000),(167941/200000)), ((279133/500000),(34791/40000)), ((596757/1000000),(167941/200000)), ((403/2500),(12259/31250)), ((54661/250000),(256849/500000)), ((8983/20000),(777093/1000000)), ((226453/500000),(149597/200000)), ((737411/1000000),1), ((7853/62500),(408563/1000000)), ((144799/500000),(56829/100000)), ((209463/250000),1)]

def box0 : Box := [((24999/200000),(503277/1000000)), ((128077/1000000),(413347/1000000)), ((4371/8000),(872039/1000000)), ((557393/1000000),(851119/1000000)), ((4371/8000),(872039/1000000)), ((9114/15625),(851119/1000000)), ((38527/250000),(413347/1000000)), ((43517/200000),(54389/100000)), ((53717/125000),(780237/1000000)), ((449293/1000000),(11924/15625)), ((724951/1000000),1), ((62503/500000),(418357/1000000)), ((123691/500000),(572057/1000000)), ((400129/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24999/200000)⟩, ⟨1,1,true,(128077/1000000)⟩, ⟨2,3,true,(557393/1000000)⟩, ⟨2,11,false,(418357/1000000)⟩, ⟨3,10,true,(724951/1000000)⟩, ⟨4,0,false,(503277/1000000)⟩, ⟨5,11,true,(62503/500000)⟩, ⟨6,5,true,(9114/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24999/200000),(503277/1000000)), ((128077/1000000),(413347/1000000)), ((4371/8000),(871921/1000000)), ((557393/1000000),(851119/1000000)), ((4371/8000),(872039/1000000)), ((9114/15625),(844007/1000000)), ((38527/250000),(413347/1000000)), ((54499/250000),(268407/500000)), ((53717/125000),(780237/1000000)), ((449293/1000000),(756557/1000000)), ((724951/1000000),1), ((62503/500000),(418357/1000000)), ((137931/500000),(570223/1000000)), ((821763/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(137931/500000)⟩, ⟨8,2,false,(871921/1000000)⟩, ⟨9,12,false,(570223/1000000)⟩, ⟨10,5,false,(844007/1000000)⟩, ⟨10,13,true,(821763/1000000)⟩, ⟨11,7,false,(268407/500000)⟩, ⟨12,9,false,(756557/1000000)⟩, ⟨13,7,true,(54499/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24999/200000),(503277/1000000)), ((128077/1000000),(413347/1000000)), ((4371/8000),(871921/1000000)), ((557393/1000000),(844007/1000000)), ((4371/8000),(871921/1000000)), ((9114/15625),(844007/1000000)), ((39201/250000),(404561/1000000)), ((54499/250000),(263851/500000)), ((111511/250000),(779011/1000000)), ((22613/50000),(756557/1000000)), ((724951/1000000),1), ((62503/500000),(418357/1000000)), ((137931/500000),(570223/1000000)), ((821763/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(39201/250000)⟩, ⟨15,6,false,(404561/1000000)⟩, ⟨16,8,false,(779011/1000000)⟩, ⟨17,9,true,(22613/50000)⟩, ⟨18,8,true,(111511/250000)⟩, ⟨19,7,false,(263851/500000)⟩, ⟨20,3,false,(844007/1000000)⟩, ⟨21,4,false,(871921/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62513/500000),(503277/1000000)), ((25883/200000),(404561/1000000)), ((4371/8000),(870651/1000000)), ((557393/1000000),(843643/1000000)), ((4371/8000),(870651/1000000)), ((9114/15625),(843643/1000000)), ((39201/250000),(404561/1000000)), ((54499/250000),(263851/500000)), ((111511/250000),(779011/1000000)), ((22613/50000),(756557/1000000)), ((724951/1000000),1), ((62513/500000),(418357/1000000)), ((137931/500000),(570223/1000000)), ((821763/1000000),1)]
def cutGroup3 : List Cut := [⟨22,0,true,(62513/500000)⟩, ⟨23,11,true,(62513/500000)⟩, ⟨24,2,false,(870651/1000000)⟩, ⟨25,4,false,(870651/1000000)⟩, ⟨26,3,false,(843643/1000000)⟩, ⟨27,5,false,(843643/1000000)⟩, ⟨28,1,true,(25883/200000)⟩, ⟨29,1,false,(404561/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62733/500000),(503277/1000000)), ((64747/500000),(404561/1000000)), ((557393/1000000),(870651/1000000)), ((139447/250000),(843643/1000000)), ((557393/1000000),(870651/1000000)), ((9114/15625),(843643/1000000)), ((39201/250000),(404561/1000000)), ((54499/250000),(263851/500000)), ((111511/250000),(779011/1000000)), ((22613/50000),(756557/1000000)), ((367081/500000),1), ((62513/500000),(410881/1000000)), ((137931/500000),(570223/1000000)), ((821763/1000000),1)]
def cutGroup4 : List Cut := [⟨30,4,true,(557393/1000000)⟩, ⟨31,2,true,(275697/500000)⟩, ⟨32,2,true,(557393/1000000)⟩, ⟨0,0,true,(62733/500000)⟩, ⟨1,1,true,(64747/500000)⟩, ⟨2,3,true,(139447/250000)⟩, ⟨2,11,false,(410881/1000000)⟩, ⟨3,10,true,(367081/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62733/500000),(495801/1000000)), ((64747/500000),(404561/1000000)), ((557393/1000000),(108813/125000)), ((139447/250000),(843643/1000000)), ((557393/1000000),(870651/1000000)), ((592327/1000000),(13148/15625)), ((39201/250000),(404561/1000000)), ((54499/250000),(263851/500000)), ((111511/250000),(779011/1000000)), ((22613/50000),(756557/1000000)), ((367081/500000),1), ((125479/1000000),(410881/1000000)), ((56801/200000),(113767/200000)), ((6657/8000),1)]
def cutGroup5 : List Cut := [⟨4,0,false,(495801/1000000)⟩, ⟨5,11,true,(125479/1000000)⟩, ⟨6,5,true,(592327/1000000)⟩, ⟨7,12,true,(56801/200000)⟩, ⟨8,2,false,(108813/125000)⟩, ⟨9,12,false,(113767/200000)⟩, ⟨10,5,false,(13148/15625)⟩, ⟨10,13,true,(6657/8000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62733/500000),(495801/1000000)), ((64747/500000),(404561/1000000)), ((557393/1000000),(108813/125000)), ((139447/250000),(843643/1000000)), ((557393/1000000),(870651/1000000)), ((592327/1000000),(13148/15625)), ((79703/500000),(397609/1000000)), ((54617/250000),(523807/1000000)), ((7002/15625),(155523/200000)), ((113183/250000),(187541/250000)), ((367081/500000),1), ((125479/1000000),(410881/1000000)), ((56801/200000),(113767/200000)), ((6657/8000),1)]
def cutGroup6 : List Cut := [⟨11,7,false,(523807/1000000)⟩, ⟨12,9,false,(187541/250000)⟩, ⟨13,7,true,(54617/250000)⟩, ⟨14,6,true,(79703/500000)⟩, ⟨15,6,false,(397609/1000000)⟩, ⟨16,8,false,(155523/200000)⟩, ⟨17,9,true,(113183/250000)⟩, ⟨18,8,true,(7002/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1961/15625),(495801/1000000)), ((64747/500000),(404561/1000000)), ((557393/1000000),(435053/500000)), ((139447/250000),(33653/40000)), ((557393/1000000),(435053/500000)), ((592327/1000000),(13148/15625)), ((79703/500000),(397609/1000000)), ((54617/250000),(523153/1000000)), ((7002/15625),(155523/200000)), ((113183/250000),(187541/250000)), ((367081/500000),1), ((1961/15625),(410881/1000000)), ((56801/200000),(113767/200000)), ((6657/8000),1)]
def cutGroup7 : List Cut := [⟨19,7,false,(523153/1000000)⟩, ⟨20,3,false,(13148/15625)⟩, ⟨21,4,false,(108813/125000)⟩, ⟨22,0,true,(1961/15625)⟩, ⟨23,11,true,(1961/15625)⟩, ⟨24,2,false,(435053/500000)⟩, ⟨25,4,false,(435053/500000)⟩, ⟨26,3,false,(33653/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31411/250000),(495801/1000000)), ((64973/500000),(397609/1000000)), ((139447/250000),(435053/500000)), ((279133/500000),(33653/40000)), ((139447/250000),(435053/500000)), ((592327/1000000),(33653/40000)), ((79703/500000),(397609/1000000)), ((54617/250000),(523153/1000000)), ((7002/15625),(155523/200000)), ((113183/250000),(187541/250000)), ((367081/500000),1), ((1961/15625),(410881/1000000)), ((56801/200000),(113767/200000)), ((6657/8000),1)]
def cutGroup8 : List Cut := [⟨27,5,false,(33653/40000)⟩, ⟨28,1,true,(406/3125)⟩, ⟨29,1,false,(397609/1000000)⟩, ⟨30,4,true,(139447/250000)⟩, ⟨32,2,true,(139447/250000)⟩, ⟨0,0,true,(31411/250000)⟩, ⟨1,1,true,(64973/500000)⟩, ⟨2,3,true,(279133/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31411/250000),(493483/1000000)), ((64973/500000),(397609/1000000)), ((139447/250000),(435027/500000)), ((279133/500000),(33653/40000)), ((139447/250000),(435053/500000)), ((596757/1000000),(33653/40000)), ((79703/500000),(397609/1000000)), ((54617/250000),(523153/1000000)), ((7002/15625),(155523/200000)), ((113183/250000),(187541/250000)), ((737411/1000000),1), ((7853/62500),(408563/1000000)), ((144799/500000),(56829/100000)), ((6657/8000),1)]
def cutGroup9 : List Cut := [⟨2,11,false,(408563/1000000)⟩, ⟨3,10,true,(737411/1000000)⟩, ⟨4,0,false,(493483/1000000)⟩, ⟨5,11,true,(7853/62500)⟩, ⟨6,5,true,(596757/1000000)⟩, ⟨7,12,true,(144799/500000)⟩, ⟨8,2,false,(435027/500000)⟩, ⟨9,12,false,(56829/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31411/250000),(493483/1000000)), ((64973/500000),(397609/1000000)), ((139447/250000),(435027/500000)), ((279133/500000),(33653/40000)), ((139447/250000),(435053/500000)), ((596757/1000000),(209949/250000)), ((403/2500),(12259/31250)), ((54661/250000),(256849/500000)), ((7002/15625),(777093/1000000)), ((113183/250000),(149597/200000)), ((737411/1000000),1), ((7853/62500),(408563/1000000)), ((144799/500000),(56829/100000)), ((209463/250000),1)]
def cutGroup10 : List Cut := [⟨10,5,false,(209949/250000)⟩, ⟨10,13,true,(209463/250000)⟩, ⟨11,7,false,(256849/500000)⟩, ⟨12,9,false,(149597/200000)⟩, ⟨13,7,true,(54661/250000)⟩, ⟨14,6,true,(403/2500)⟩, ⟨15,6,false,(12259/31250)⟩, ⟨16,8,false,(777093/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((125657/1000000),(493483/1000000)), ((64973/500000),(397609/1000000)), ((139447/250000),(34791/40000)), ((279133/500000),(167941/200000)), ((139447/250000),(34791/40000)), ((596757/1000000),(209949/250000)), ((403/2500),(12259/31250)), ((54661/250000),(256849/500000)), ((8983/20000),(777093/1000000)), ((226453/500000),(149597/200000)), ((737411/1000000),1), ((7853/62500),(408563/1000000)), ((144799/500000),(56829/100000)), ((209463/250000),1)]
def cutGroup11 : List Cut := [⟨17,9,true,(226453/500000)⟩, ⟨18,8,true,(8983/20000)⟩, ⟨20,3,false,(209949/250000)⟩, ⟨21,4,false,(435027/500000)⟩, ⟨22,0,true,(125657/1000000)⟩, ⟨24,2,false,(34791/40000)⟩, ⟨25,4,false,(34791/40000)⟩, ⟨26,3,false,(167941/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨27,5,false,(167941/200000)⟩, ⟨28,1,true,(130243/1000000)⟩, ⟨29,1,false,(12259/31250)⟩, ⟨30,4,true,(279133/500000)⟩, ⟨32,2,true,(279133/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmmmpp
