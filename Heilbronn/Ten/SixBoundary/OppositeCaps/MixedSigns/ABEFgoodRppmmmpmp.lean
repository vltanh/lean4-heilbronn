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

/-! The scalar contradiction of the AB/EF route Rppmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmpmp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,4) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht5 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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
  have hf18 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (2,5,6) true) :: tb18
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

def seeds : List Endpoint := [⟨458, false, (1298235891/2761000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3079326915889/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,1,8) false (52720221287/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52720221287/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 3 8 9
def clause : Clause := [[(-1,[38, 579]), (1,[389, 57]), (-1,[89, 357]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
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
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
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
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 2 3 8 9
def clause : Clause := [[(-1,[238, 579]), (1,[389, 257]), (-1,[289, 357]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    signed_clause hs C83.terms (by
      have h := p.upper_area.2
      norm_num [C83.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 75, 40], ⟨57, false, (63/125)⟩⟩, ⟨.polynomial 1, [3, 46, 29], ⟨378, false, (342769/1000000)⟩⟩, ⟨.polynomial 2, [92, 75, 90, 82, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [92, 55, 90, 62, 13], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [71, 64, 68, 65, 9], ⟨234, true, (54067/500000)⟩⟩, ⟨.polynomial 5, [67, 55, 64, 62, 11], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [73, 50, 70, 52, 7], ⟨235, true, (171769/1000000)⟩⟩, ⟨.polynomial 6, [74, 51, 71, 53, 20], ⟨138, true, (787/5000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (787/5000)⟩, ⟨235, true, (171769/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨378, false, (342769/1000000)⟩, ⟨57, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [97, 44, 83, 69, 26], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 8, [92, 37, 82, 54, 11], ⟨57, true, (102443/500000)⟩⟩, ⟨.polynomial 9, [3, 48, 64, 59, 21], ⟨359, true, (33991/250000)⟩⟩, ⟨.polynomial 10, [57, 39, 56, 41, 13], ⟨157, true, (29041/250000)⟩⟩, ⟨.polynomial 11, [99, 47, 83, 73, 30], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [95, 42, 84, 59, 29], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 13, [11, 58, 87, 78, 21], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 14, [74, 44, 2, 53, 21], ⟨149, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨157, true, (29041/250000)⟩, ⟨359, true, (33991/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨247, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [74, 92, 69, 94, 73, 93, 40], ⟨156, true, (113337/1000000)⟩⟩, ⟨.polynomial 16, [73, 91, 45, 106, 72, 92, 36], ⟨278, true, (112813/1000000)⟩⟩, ⟨.polynomial 17, [63, 92, 46, 102, 62, 93, 37], ⟨378, true, (113337/1000000)⟩⟩, ⟨.polynomial 18, [3, 105, 6, 95, 78, 91, 29], ⟨69, true, (47159/500000)⟩⟩, ⟨.polynomial 19, [65, 89, 48, 101, 64, 90, 18], ⟨56, true, (126163/1000000)⟩⟩, ⟨.polynomial 20, [69, 90, 58, 6, 64, 95, 35], ⟨346, true, (12969/100000)⟩⟩, ⟨.polynomial 21, [68, 91, 5, 7, 65, 95, 36], ⟨356, true, (78239/500000)⟩⟩, ⟨.polynomial 22, [66, 82, 49, 18, 9, 17, 33], ⟨369, true, (98951/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (98951/1000000)⟩, ⟨356, true, (78239/500000)⟩, ⟨346, true, (12969/100000)⟩, ⟨56, true, (126163/1000000)⟩, ⟨69, true, (47159/500000)⟩, ⟨378, true, (113337/1000000)⟩, ⟨278, true, (112813/1000000)⟩, ⟨156, true, (113337/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [68, 110, 97, 90, 9, 81, 46], ⟨268, true, (719/6250)⟩⟩, ⟨.polynomial 24, [67, 75, 62, 79, 66, 12, 34], ⟨156, true, (66427/500000)⟩⟩, ⟨.polynomial 25, [103, 71, 62, 109, 101, 72, 30], ⟨17, true, (196277/1000000)⟩⟩, ⟨.polynomial 26, [64, 72, 61, 73, 63, 4, 31], ⟨167, true, (144297/1000000)⟩⟩, ⟨.polynomial 27, [62, 17, 59, 5, 61, 73, 32], ⟨679, true, (1476/15625)⟩⟩, ⟨.polynomial 28, [105, 21, 98, 77, 103, 72, 50], ⟨468, true, (12313/100000)⟩⟩, ⟨.polynomial 29, [87, 16, 80, 76, 84, 73, 42], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 30, [16, 58, 99, 76, 110, 59, 30], ⟨389, true, (24697/200000)⟩⟩]
def state3 : List Endpoint := [⟨389, true, (24697/200000)⟩, ⟨569, true, (14397/125000)⟩, ⟨468, true, (12313/100000)⟩, ⟨679, true, (1476/15625)⟩, ⟨167, true, (144297/1000000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨156, true, (66427/500000)⟩, ⟨268, true, (719/6250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨389, true, (24697/200000)⟩, ⟨569, true, (14397/125000)⟩, ⟨468, true, (12313/100000)⟩, ⟨679, true, (1476/15625)⟩, ⟨167, true, (144297/1000000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨156, true, (66427/500000)⟩, ⟨268, true, (719/6250)⟩, ⟨369, true, (98951/1000000)⟩, ⟨356, true, (78239/500000)⟩, ⟨346, true, (12969/100000)⟩, ⟨56, true, (126163/1000000)⟩, ⟨69, true, (47159/500000)⟩, ⟨378, true, (113337/1000000)⟩, ⟨278, true, (112813/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨157, true, (29041/250000)⟩, ⟨57, true, (102443/500000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 66, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 89, 91, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 113, 115, 117, 118, 119, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [23, 49, 71, 62, 73, 58, 27], ⟨257, true, (121677/1000000)⟩⟩, ⟨.polynomial 32, [62, 82, 83, 61, 17, 7, 46], ⟨168, true, (3753/31250)⟩⟩, ⟨.polynomial 33, [25, 6, 67, 70, 79, 56, 36], ⟨367, true, (93817/1000000)⟩⟩, ⟨.polynomial 34, [64, 15, 85, 11, 19, 4, 48], ⟨689, true, (24597/200000)⟩⟩, ⟨.polynomial 35, [92, 88, 26], ⟨24, true, (306173/1000000)⟩⟩, ⟨.polynomial 36, [90, 89, 15], ⟨34, true, (31569/100000)⟩⟩, ⟨.polynomial 37, [91, 85, 3], ⟨37, true, (279817/1000000)⟩⟩, ⟨.polynomial 38, [90, 12, 62], ⟨14, true, (382277/1000000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (382277/1000000)⟩, ⟨37, true, (279817/1000000)⟩, ⟨34, true, (31569/100000)⟩, ⟨24, true, (306173/1000000)⟩, ⟨689, true, (24597/200000)⟩, ⟨367, true, (93817/1000000)⟩, ⟨168, true, (3753/31250)⟩, ⟨257, true, (121677/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 86, 10], ⟨48, true, (30913/100000)⟩⟩, ⟨.polynomial 40, [29, 47, 59], ⟨78, false, (578609/1000000)⟩⟩, ⟨.polynomial 41, [86, 77, 18], ⟨239, true, (284951/1000000)⟩⟩, ⟨.polynomial 42, [32, 10, 69], ⟨245, true, (6697/20000)⟩⟩, ⟨.polynomial 43, [82, 81, 18], ⟨125, true, (159427/500000)⟩⟩, ⟨.polynomial 44, [83, 80, 14], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 45, [13, 28, 64], ⟨258, true, (32749/100000)⟩⟩, ⟨.polynomial 46, [84, 83, 19], ⟨127, true, (330297/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (330297/1000000)⟩, ⟨258, true, (32749/100000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (159427/500000)⟩, ⟨245, true, (6697/20000)⟩, ⟨239, true, (284951/1000000)⟩, ⟨78, false, (578609/1000000)⟩, ⟨48, true, (30913/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [23, 83, 12], ⟨289, true, (13241/40000)⟩⟩, ⟨.polynomial 48, [79, 30, 67], ⟨358, true, (299337/1000000)⟩⟩, ⟨.polynomial 49, [73, 72, 22], ⟨146, true, (330297/1000000)⟩⟩, ⟨.polynomial 50, [73, 71, 22], ⟨469, true, (17529/62500)⟩⟩, ⟨.polynomial 51, [11, 67], ⟨248, true, (161/1600)⟩⟩, ⟨.polynomial 52, [108, 11], ⟨28, true, (121197/1000000)⟩⟩, ⟨.polynomial 53, [14, 64], ⟨15, true, (31109/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [69, 93, 34, 111, 16, 98, 85], ⟨367, true, (118179/1000000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (118179/1000000)⟩, ⟨15, true, (31109/250000)⟩, ⟨28, true, (121197/1000000)⟩, ⟨248, true, (161/1600)⟩, ⟨469, true, (17529/62500)⟩, ⟨146, true, (330297/1000000)⟩, ⟨358, true, (299337/1000000)⟩, ⟨289, true, (13241/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [70, 94, 35, 112, 40, 98, 6], ⟨368, true, (24653/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 34, 36, 110, 16, 89, 82], ⟨468, true, (26317/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [70, 86, 107, 111, 46, 88, 45], ⟨567, true, (11203/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [70, 3, 106, 112, 4, 90, 46], ⟨156, true, (161093/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [69, 83, 33, 111, 23, 100], ⟨247, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [70, 84, 34, 112, 53, 62, 47], ⟨279, false, (635231/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [71, 85, 35, 113, 24, 95], ⟨347, true, (46507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [71, 5, 109, 115, 73, 56], ⟨456, false, (288817/500000)⟩⟩]
def state7 : List Endpoint := [⟨456, false, (288817/500000)⟩, ⟨347, true, (46507/500000)⟩, ⟨279, false, (635231/1000000)⟩, ⟨247, true, (123529/1000000)⟩, ⟨156, true, (161093/1000000)⟩, ⟨567, true, (11203/100000)⟩, ⟨468, true, (26317/200000)⟩, ⟨368, true, (24653/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨456, false, (288817/500000)⟩, ⟨347, true, (46507/500000)⟩, ⟨279, false, (635231/1000000)⟩, ⟨247, true, (123529/1000000)⟩, ⟨156, true, (161093/1000000)⟩, ⟨567, true, (11203/100000)⟩, ⟨468, true, (26317/200000)⟩, ⟨368, true, (24653/200000)⟩, ⟨367, true, (118179/1000000)⟩, ⟨28, true, (121197/1000000)⟩, ⟨248, true, (161/1600)⟩, ⟨469, true, (17529/62500)⟩, ⟨146, true, (330297/1000000)⟩, ⟨358, true, (299337/1000000)⟩, ⟨289, true, (13241/40000)⟩, ⟨127, true, (330297/1000000)⟩, ⟨258, true, (32749/100000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (159427/500000)⟩, ⟨245, true, (6697/20000)⟩, ⟨239, true, (284951/1000000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨168, true, (3753/31250)⟩, ⟨257, true, (121677/1000000)⟩, ⟨389, true, (24697/200000)⟩, ⟨167, true, (144297/1000000)⟩, ⟨268, true, (719/6250)⟩, ⟨369, true, (98951/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨57, true, (102443/500000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 30, 31, 32, 36, 39, 40, 47, 48, 49, 52, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 22, 78, 81, 89, 77, 76], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [45, 66, 73, 0, 15, 25, 55], ⟨689, true, (32709/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [45, 65, 25, 5, 78, 70, 15], ⟨378, true, (6497/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 15, 75, 35, 20, 64, 59], ⟨569, true, (21431/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 64, 19, 7, 21, 65, 60], ⟨579, true, (7193/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [46, 16, 76, 37, 93, 26, 85], ⟨16, true, (123693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [46, 10, 78, 79, 39, 76, 75], ⟨346, true, (8197/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [45, 3, 78, 80, 26, 81], ⟨246, true, (127071/1000000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (127071/1000000)⟩, ⟨346, true, (8197/50000)⟩, ⟨16, true, (123693/1000000)⟩, ⟨579, true, (7193/62500)⟩, ⟨569, true, (21431/125000)⟩, ⟨378, true, (6497/50000)⟩, ⟨689, true, (32709/250000)⟩, ⟨236, true, (28993/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [46, 4, 79, 81, 50, 72, 36], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [47, 5, 80, 82, 50, 70], ⟨469, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [46, 73, 76, 11, 87, 85, 28], ⟨127, true, (22137/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [47, 74, 77, 12, 10, 3, 84], ⟨267, true, (102429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [48, 75, 78, 13, 32, 86, 29], ⟨279, true, (355253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [49, 76, 79, 14, 43, 41, 69], ⟨179, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [50, 77, 80, 15, 41, 25, 10], ⟨679, true, (70471/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [49, 70, 12, 81, 44, 61], ⟨78, false, (274309/500000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (274309/500000)⟩, ⟨679, true, (70471/500000)⟩, ⟨179, true, (47547/500000)⟩, ⟨279, true, (355253/1000000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨127, true, (22137/62500)⟩, ⟨469, false, (1297/2000)⟩, ⟨146, false, (79083/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [16, 21, 75, 79, 26, 32, 42], ⟨278, true, (139471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [17, 22, 76, 80, 85, 30, 24], ⟨378, true, (131093/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [9, 43, 77, 78, 61, 36, 91], ⟨257, false, (426603/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [9, 4, 76, 78, 52, 18, 39], ⟨237, true, (67307/500000)⟩⟩, ⟨.polynomial 54, [107, 104, 12], ⟨24, true, (313071/1000000)⟩⟩, ⟨.polynomial 55, [108, 100, 9], ⟨27, true, (288429/1000000)⟩⟩, ⟨.polynomial 56, [107, 106, 15], ⟨34, true, (17497/50000)⟩⟩, ⟨.polynomial 57, [108, 17, 88], ⟨13, true, (309693/1000000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (309693/1000000)⟩, ⟨34, true, (17497/50000)⟩, ⟨27, true, (288429/1000000)⟩, ⟨24, true, (313071/1000000)⟩, ⟨237, true, (67307/500000)⟩, ⟨257, false, (426603/1000000)⟩, ⟨378, true, (131093/1000000)⟩, ⟨278, true, (139471/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [109, 103, 32], ⟨37, true, (304179/1000000)⟩⟩, ⟨.polynomial 59, [109, 103, 31], ⟨48, true, (63517/200000)⟩⟩, ⟨.polynomial 60, [25, 98, 91], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 61, [26, 98, 54], ⟨239, true, (307923/1000000)⟩⟩, ⟨.polynomial 62, [31, 51, 91], ⟨245, true, (169103/500000)⟩⟩, ⟨.polynomial 63, [52, 12, 84], ⟨258, true, (88537/250000)⟩⟩, ⟨.polynomial 64, [103, 101, 26], ⟨259, true, (44681/125000)⟩⟩, ⟨.polynomial 65, [57, 102, 29], ⟨289, true, (84719/250000)⟩⟩]
def state11 : List Endpoint := [⟨289, true, (84719/250000)⟩, ⟨259, true, (44681/125000)⟩, ⟨258, true, (88537/250000)⟩, ⟨245, true, (169103/500000)⟩, ⟨239, true, (307923/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (63517/200000)⟩, ⟨37, true, (304179/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [98, 14, 87], ⟨358, true, (317093/1000000)⟩⟩, ⟨.polynomial 66, [96, 92, 38], ⟨456, true, (29803/100000)⟩⟩, ⟨.polynomial 67, [93, 91, 19], ⟨469, true, (163471/500000)⟩⟩, ⟨.polynomial 68, [66, 113, 117, 114, 19], ⟨56, true, (19047/125000)⟩⟩, ⟨.polynomial 4, [9, 46, 112, 111, 73], ⟨234, true, (113439/1000000)⟩⟩, ⟨.polynomial 69, [40, 108, 111, 25, 39], ⟨246, true, (12999/100000)⟩⟩, ⟨.polynomial 70, [15, 98, 121, 107, 86], ⟨347, true, (24311/250000)⟩⟩, ⟨.polynomial 11, [127, 67, 119, 114, 87], ⟨129, true, (97783/1000000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (97783/1000000)⟩, ⟨347, true, (24311/250000)⟩, ⟨246, true, (12999/100000)⟩, ⟨234, true, (113439/1000000)⟩, ⟨56, true, (19047/125000)⟩, ⟨469, true, (163471/500000)⟩, ⟨456, true, (29803/100000)⟩, ⟨358, true, (317093/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨129, true, (97783/1000000)⟩, ⟨347, true, (24311/250000)⟩, ⟨246, true, (12999/100000)⟩, ⟨234, true, (113439/1000000)⟩, ⟨56, true, (19047/125000)⟩, ⟨469, true, (163471/500000)⟩, ⟨456, true, (29803/100000)⟩, ⟨358, true, (317093/1000000)⟩, ⟨289, true, (84719/250000)⟩, ⟨259, true, (44681/125000)⟩, ⟨258, true, (88537/250000)⟩, ⟨245, true, (169103/500000)⟩, ⟨239, true, (307923/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (63517/200000)⟩, ⟨37, true, (304179/1000000)⟩, ⟨13, true, (309693/1000000)⟩, ⟨34, true, (17497/50000)⟩, ⟨27, true, (288429/1000000)⟩, ⟨24, true, (313071/1000000)⟩, ⟨237, true, (67307/500000)⟩, ⟨257, false, (426603/1000000)⟩, ⟨78, false, (274309/500000)⟩, ⟨179, true, (47547/500000)⟩, ⟨279, true, (355253/1000000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨127, true, (22137/62500)⟩, ⟨469, false, (1297/2000)⟩, ⟨346, true, (8197/50000)⟩, ⟨16, true, (123693/1000000)⟩, ⟨579, true, (7193/62500)⟩, ⟨569, true, (21431/125000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, false, (288817/500000)⟩, ⟨279, false, (635231/1000000)⟩, ⟨156, true, (161093/1000000)⟩, ⟨567, true, (11203/100000)⟩, ⟨28, true, (121197/1000000)⟩, ⟨146, true, (330297/1000000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨257, true, (121677/1000000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 30, 33, 34, 35, 36, 39, 40, 42, 44, 45, 49, 52, 61, 63, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [16, 63, 85, 74, 55], ⟨139, true, (26319/250000)⟩⟩, ⟨.polynomial 13, [38, 8, 87, 83, 48], ⟨38, true, (30671/250000)⟩⟩, ⟨.polynomial 14, [82, 65, 2, 70, 48], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [43, 17, 65, 22, 13, 90, 60], ⟨278, true, (145933/1000000)⟩⟩, ⟨.polynomial 17, [77, 18, 66, 21, 11, 91, 61], ⟨378, true, (132709/1000000)⟩⟩, ⟨.polynomial 18, [2, 96, 5, 93, 85, 34, 55], ⟨69, true, (11869/100000)⟩⟩, ⟨.polynomial 21, [80, 89, 41, 4, 78, 92, 59], ⟨356, true, (33197/200000)⟩⟩, ⟨.polynomial 71, [95, 17, 90, 18, 21, 86, 67], ⟨468, true, (68061/500000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (68061/500000)⟩, ⟨356, true, (33197/200000)⟩, ⟨69, true, (11869/100000)⟩, ⟨378, true, (132709/1000000)⟩, ⟨278, true, (145933/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨38, true, (30671/250000)⟩, ⟨139, true, (26319/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [15, 99, 94, 40, 6, 87, 67], ⟨268, true, (138487/1000000)⟩⟩, ⟨.polynomial 24, [80, 86, 47, 18, 15, 9, 58], ⟨156, true, (181053/1000000)⟩⟩, ⟨.polynomial 25, [49, 83, 77, 100, 97, 84, 54], ⟨17, true, (4267/20000)⟩⟩, ⟨.polynomial 26, [49, 84, 77, 85, 78, 4, 55], ⟨167, true, (154349/1000000)⟩⟩, ⟨.polynomial 72, [9, 44, 12, 40, 92, 84, 62], ⟨369, true, (20973/200000)⟩⟩, ⟨.polynomial 73, [81, 33, 22, 14, 93, 86, 64], ⟨379, true, (162059/1000000)⟩⟩, ⟨.polynomial 74, [17, 4, 90, 93, 27, 20, 64], ⟨356, true, (86261/500000)⟩⟩, ⟨.polynomial 31, [18, 45, 95, 88, 27, 85, 58], ⟨257, true, (128561/1000000)⟩⟩]
def state14 : List Endpoint := [⟨257, true, (128561/1000000)⟩, ⟨356, true, (86261/500000)⟩, ⟨379, true, (162059/1000000)⟩, ⟨369, true, (20973/200000)⟩, ⟨167, true, (154349/1000000)⟩, ⟨17, true, (4267/20000)⟩, ⟨156, true, (181053/1000000)⟩, ⟨268, true, (138487/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [98, 46, 24, 89, 28, 78, 37], ⟨389, true, (41523/250000)⟩⟩, ⟨.polynomial 76, [34, 79, 104, 24, 32, 86, 71], ⟨347, true, (2061/20000)⟩⟩, ⟨.polynomial 32, [25, 47, 104, 90, 16, 8, 77], ⟨168, true, (143727/1000000)⟩⟩, ⟨.polynomial 34, [26, 13, 105, 6, 17, 50, 78], ⟨689, true, (149967/1000000)⟩⟩, ⟨.polynomial 35, [111, 108, 22], ⟨24, true, (31599/100000)⟩⟩, ⟨.polynomial 38, [108, 10, 88], ⟨14, true, (7987/20000)⟩⟩, ⟨.polynomial 39, [110, 105, 14], ⟨48, true, (161061/500000)⟩⟩, ⟨.polynomial 41, [55, 100, 10], ⟨239, true, (313837/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (313837/1000000)⟩, ⟨48, true, (161061/500000)⟩, ⟨14, true, (7987/20000)⟩, ⟨24, true, (31599/100000)⟩, ⟨689, true, (149967/1000000)⟩, ⟨168, true, (143727/1000000)⟩, ⟨347, true, (2061/20000)⟩, ⟨389, true, (41523/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [103, 102, 14], ⟨125, true, (367053/1000000)⟩⟩, ⟨.polynomial 45, [9, 21, 87], ⟨258, true, (183747/500000)⟩⟩, ⟨.polynomial 47, [17, 103, 6], ⟨289, true, (190727/500000)⟩⟩, ⟨.polynomial 77, [9, 100, 97], ⟨345, true, (5781/20000)⟩⟩, ⟨.polynomial 48, [101, 23, 90], ⟨358, true, (318709/1000000)⟩⟩, ⟨.polynomial 49, [96, 95, 17], ⟨146, true, (340349/1000000)⟩⟩, ⟨.polynomial 51, [7, 91], ⟨248, true, (52427/500000)⟩⟩, ⟨.polynomial 52, [49, 53], ⟨28, true, (133749/1000000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (133749/1000000)⟩, ⟨248, true, (52427/500000)⟩, ⟨146, true, (340349/1000000)⟩, ⟨358, true, (318709/1000000)⟩, ⟨345, true, (5781/20000)⟩, ⟨289, true, (190727/500000)⟩, ⟨258, true, (183747/500000)⟩, ⟨125, true, (367053/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 78, [50, 66], ⟨29, true, (109329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [93, 112, 37, 124, 48, 53, 106], ⟨367, true, (130653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [93, 19, 38, 123, 11, 109, 103], ⟨468, true, (69049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 20, 39, 124, 120, 34, 98], ⟨169, true, (47567/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [92, 103, 25, 123, 15, 117], ⟨247, true, (124741/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [93, 104, 26, 124, 4, 86, 37], ⟨279, false, (634407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [91, 19, 121, 67, 131, 51, 120], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 111, 117, 0, 63, 25, 62], ⟨679, true, (141189/1000000)⟩⟩]
def state17 : List Endpoint := [⟨679, true, (141189/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨279, false, (634407/1000000)⟩, ⟨247, true, (124741/1000000)⟩, ⟨169, true, (47567/500000)⟩, ⟨468, true, (69049/500000)⟩, ⟨367, true, (130653/1000000)⟩, ⟨29, true, (109329/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨679, true, (141189/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨279, false, (634407/1000000)⟩, ⟨247, true, (124741/1000000)⟩, ⟨169, true, (47567/500000)⟩, ⟨468, true, (69049/500000)⟩, ⟨367, true, (130653/1000000)⟩, ⟨28, true, (133749/1000000)⟩, ⟨248, true, (52427/500000)⟩, ⟨146, true, (340349/1000000)⟩, ⟨358, true, (318709/1000000)⟩, ⟨345, true, (5781/20000)⟩, ⟨289, true, (190727/500000)⟩, ⟨258, true, (183747/500000)⟩, ⟨125, true, (367053/1000000)⟩, ⟨239, true, (313837/1000000)⟩, ⟨14, true, (7987/20000)⟩, ⟨347, true, (2061/20000)⟩, ⟨389, true, (41523/250000)⟩, ⟨257, true, (128561/1000000)⟩, ⟨356, true, (86261/500000)⟩, ⟨369, true, (20973/200000)⟩, ⟨167, true, (154349/1000000)⟩, ⟨156, true, (181053/1000000)⟩, ⟨268, true, (138487/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨38, true, (30671/250000)⟩, ⟨246, true, (12999/100000)⟩, ⟨234, true, (113439/1000000)⟩, ⟨469, true, (163471/500000)⟩, ⟨456, true, (29803/100000)⟩, ⟨259, true, (44681/125000)⟩, ⟨123, true, (75493/250000)⟩, ⟨279, true, (355253/1000000)⟩, ⟨267, true, (102429/1000000)⟩, ⟨127, true, (22137/62500)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨567, true, (11203/100000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 23, 24, 25, 27, 28, 30, 31, 37, 38, 42, 43, 45, 46, 49, 53, 64, 65, 66, 67, 73, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [49, 67, 19, 3, 79, 72, 10], ⟨378, true, (33451/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 10, 76, 28, 32, 66, 61], ⟨569, true, (195687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 66, 37, 5, 33, 67, 62], ⟨579, true, (121059/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 32, 77, 30, 91, 19, 85], ⟨16, true, (25101/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 65, 37, 7, 92, 20, 86], ⟨17, true, (217167/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [51, 28, 80, 81, 33, 16, 78], ⟨346, true, (84591/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [50, 4, 80, 82, 85, 16, 24], ⟨368, true, (8119/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 5, 81, 83, 55, 75, 32], ⟨146, false, (126531/200000)⟩⟩]
def state18 : List Endpoint := [⟨146, false, (126531/200000)⟩, ⟨368, true, (8119/62500)⟩, ⟨346, true, (84591/500000)⟩, ⟨17, true, (217167/1000000)⟩, ⟨16, true, (25101/200000)⟩, ⟨579, true, (121059/1000000)⟩, ⟨569, true, (195687/1000000)⟩, ⟨378, true, (33451/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [10, 8, 82, 42, 11, 85], ⟨246, true, (4073/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 76, 79, 26, 41, 87, 23], ⟨127, true, (189349/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [52, 77, 80, 27, 25, 87, 41], ⟨279, true, (384669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [53, 78, 81, 28, 32, 40, 9], ⟨679, true, (39553/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [52, 71, 11, 82, 38, 63], ⟨78, false, (2733/5000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [53, 72, 12, 83, 14, 89, 37], ⟨267, true, (105539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [51, 52, 77, 81, 22, 27, 38], ⟨278, true, (76277/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [52, 53, 78, 82, 87, 25, 8], ⟨378, true, (135281/1000000)⟩⟩]
def state19 : List Endpoint := [⟨378, true, (135281/1000000)⟩, ⟨278, true, (76277/500000)⟩, ⟨267, true, (105539/1000000)⟩, ⟨78, false, (2733/5000)⟩, ⟨679, true, (39553/250000)⟩, ⟨279, true, (384669/1000000)⟩, ⟨127, true, (189349/500000)⟩, ⟨246, true, (4073/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [8, 38, 79, 80, 65, 30, 92], ⟨257, false, (209757/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [53, 5, 78, 80, 45, 18, 32], ⟨237, true, (142947/1000000)⟩⟩, ⟨.polynomial 54, [105, 103, 9], ⟨24, true, (19771/62500)⟩⟩, ⟨.polynomial 55, [106, 100, 5], ⟨27, true, (291539/1000000)⟩⟩, ⟨.polynomial 56, [106, 105, 14], ⟨34, true, (177591/500000)⟩⟩, ⟨.polynomial 57, [107, 17, 90], ⟨13, true, (62301/200000)⟩⟩, ⟨.polynomial 58, [108, 103, 28], ⟨37, true, (316653/1000000)⟩⟩, ⟨.polynomial 79, [107, 18, 87], ⟨14, true, (403167/1000000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (403167/1000000)⟩, ⟨37, true, (316653/1000000)⟩, ⟨13, true, (62301/200000)⟩, ⟨34, true, (177591/500000)⟩, ⟨27, true, (291539/1000000)⟩, ⟨24, true, (19771/62500)⟩, ⟨237, true, (142947/1000000)⟩, ⟨257, false, (209757/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [109, 104, 29], ⟨48, true, (162049/500000)⟩⟩, ⟨.polynomial 60, [26, 100, 94], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 61, [27, 100, 47], ⟨239, true, (158337/500000)⟩⟩, ⟨.polynomial 62, [30, 46, 94], ⟨245, true, (173151/500000)⟩⟩, ⟨.polynomial 63, [47, 13, 87], ⟨258, true, (74823/200000)⟩⟩, ⟨.polynomial 64, [105, 103, 27], ⟨259, true, (381687/1000000)⟩⟩, ⟨.polynomial 1, [100, 14, 89], ⟨358, true, (321281/1000000)⟩⟩, ⟨.polynomial 67, [94, 92, 19], ⟨469, true, (86053/250000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (86053/250000)⟩, ⟨358, true, (321281/1000000)⟩, ⟨259, true, (381687/1000000)⟩, ⟨258, true, (74823/200000)⟩, ⟨245, true, (173151/500000)⟩, ⟨239, true, (158337/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (162049/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [71, 112, 115, 113, 19], ⟨56, true, (76469/500000)⟩⟩, ⟨.polynomial 4, [7, 41, 112, 111, 76], ⟨234, true, (115321/1000000)⟩⟩, ⟨.polynomial 69, [37, 108, 111, 20, 36], ⟨246, true, (133739/1000000)⟩⟩, ⟨.polynomial 11, [123, 60, 117, 113, 88], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 12, [14, 96, 118, 107, 88], ⟨139, true, (105531/1000000)⟩⟩, ⟨.polynomial 13, [44, 6, 120, 116, 82], ⟨38, true, (128093/1000000)⟩⟩, ⟨.polynomial 14, [115, 98, 2, 103, 82], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 16, [58, 14, 98, 20, 10, 123, 93], ⟨278, true, (76723/500000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (76723/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨38, true, (128093/1000000)⟩, ⟨139, true, (105531/1000000)⟩, ⟨129, true, (1528/15625)⟩, ⟨246, true, (133739/1000000)⟩, ⟨234, true, (115321/1000000)⟩, ⟨56, true, (76469/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨278, true, (76723/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨38, true, (128093/1000000)⟩, ⟨139, true, (105531/1000000)⟩, ⟨129, true, (1528/15625)⟩, ⟨246, true, (133739/1000000)⟩, ⟨234, true, (115321/1000000)⟩, ⟨56, true, (76469/500000)⟩, ⟨469, true, (86053/250000)⟩, ⟨358, true, (321281/1000000)⟩, ⟨259, true, (381687/1000000)⟩, ⟨258, true, (74823/200000)⟩, ⟨245, true, (173151/500000)⟩, ⟨239, true, (158337/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (162049/500000)⟩, ⟨14, true, (403167/1000000)⟩, ⟨37, true, (316653/1000000)⟩, ⟨34, true, (177591/500000)⟩, ⟨27, true, (291539/1000000)⟩, ⟨237, true, (142947/1000000)⟩, ⟨257, false, (209757/500000)⟩, ⟨378, true, (135281/1000000)⟩, ⟨267, true, (105539/1000000)⟩, ⟨78, false, (2733/5000)⟩, ⟨679, true, (39553/250000)⟩, ⟨279, true, (384669/1000000)⟩, ⟨127, true, (189349/500000)⟩, ⟨146, false, (126531/200000)⟩, ⟨346, true, (84591/500000)⟩, ⟨17, true, (217167/1000000)⟩, ⟨16, true, (25101/200000)⟩, ⟨579, true, (121059/1000000)⟩, ⟨569, true, (195687/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨279, false, (634407/1000000)⟩, ⟨169, true, (47567/500000)⟩, ⟨146, true, (340349/1000000)⟩, ⟨289, true, (190727/500000)⟩, ⟨356, true, (86261/500000)⟩, ⟨456, true, (29803/100000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 41, 42, 44, 49, 52, 60, 70, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 18, [1, 90, 4, 88, 80, 31, 51], ⟨69, true, (60063/500000)⟩⟩, ⟨.polynomial 71, [89, 12, 84, 13, 16, 80, 61], ⟨468, true, (70391/500000)⟩⟩, ⟨.polynomial 23, [11, 92, 88, 36, 4, 81, 61], ⟨268, true, (17719/125000)⟩⟩, ⟨.polynomial 24, [74, 80, 40, 13, 43, 7, 53], ⟨156, true, (24321/125000)⟩⟩, ⟨.polynomial 26, [41, 77, 70, 78, 71, 43, 50], ⟨167, true, (157091/1000000)⟩⟩, ⟨.polynomial 72, [6, 39, 9, 34, 85, 77, 56], ⟨369, true, (13221/125000)⟩⟩, ⟨.polynomial 74, [12, 2, 82, 85, 20, 46, 57], ⟨356, true, (87827/500000)⟩⟩, ⟨.polynomial 31, [13, 39, 87, 80, 20, 77, 52], ⟨257, true, (130641/1000000)⟩⟩]
def state23 : List Endpoint := [⟨257, true, (130641/1000000)⟩, ⟨356, true, (87827/500000)⟩, ⟨369, true, (13221/125000)⟩, ⟨167, true, (157091/1000000)⟩, ⟨156, true, (24321/125000)⟩, ⟨268, true, (17719/125000)⟩, ⟨468, true, (70391/500000)⟩, ⟨69, true, (60063/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [90, 40, 46, 81, 21, 70, 29], ⟨389, true, (181601/1000000)⟩⟩, ⟨.polynomial 80, [90, 41, 10, 1, 13, 79, 59], ⟨157, true, (24161/200000)⟩⟩, ⟨.polynomial 76, [28, 72, 97, 19, 27, 79, 64], ⟨347, true, (52687/500000)⟩⟩, ⟨.polynomial 32, [20, 42, 97, 83, 13, 7, 70], ⟨168, true, (5923/40000)⟩⟩, ⟨.polynomial 81, [24, 48, 80, 90, 22, 49, 62], ⟨156, true, (97833/500000)⟩⟩, ⟨.polynomial 34, [22, 12, 99, 7, 15, 46, 72], ⟨689, true, (19547/125000)⟩⟩, ⟨.polynomial 35, [104, 102, 19], ⟨24, true, (319739/1000000)⟩⟩, ⟨.polynomial 39, [103, 98, 13], ⟨48, true, (163391/500000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (163391/500000)⟩, ⟨24, true, (319739/1000000)⟩, ⟨689, true, (19547/125000)⟩, ⟨156, true, (97833/500000)⟩, ⟨168, true, (5923/40000)⟩, ⟨347, true, (52687/500000)⟩, ⟨157, true, (24161/200000)⟩, ⟨389, true, (181601/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 41, [50, 93, 10], ⟨239, true, (317577/1000000)⟩⟩, ⟨.polynomial 43, [96, 95, 4], ⟨125, true, (190833/500000)⟩⟩, ⟨.polynomial 45, [10, 18, 80], ⟨258, true, (377087/1000000)⟩⟩, ⟨.polynomial 47, [16, 96, 5], ⟨289, true, (48891/125000)⟩⟩, ⟨.polynomial 77, [9, 93, 90], ⟨345, true, (145687/500000)⟩⟩, ⟨.polynomial 49, [88, 87, 16], ⟨146, true, (343091/1000000)⟩⟩, ⟨.polynomial 51, [6, 83], ⟨248, true, (106371/1000000)⟩⟩, ⟨.polynomial 52, [42, 47], ⟨28, true, (67883/500000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (67883/500000)⟩, ⟨248, true, (106371/1000000)⟩, ⟨146, true, (343091/1000000)⟩, ⟨345, true, (145687/500000)⟩, ⟨289, true, (48891/125000)⟩, ⟨258, true, (377087/1000000)⟩, ⟨125, true, (190833/500000)⟩, ⟨239, true, (317577/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 78, [43, 59], ⟨29, true, (55371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [85, 104, 32, 115, 43, 31, 4], ⟨346, true, (85689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [86, 105, 33, 116, 43, 46, 99], ⟨367, true, (26843/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 20, 34, 116, 112, 30, 90], ⟨169, true, (47593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [86, 100, 59, 117, 71, 101, 18], ⟨567, true, (28171/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [85, 96, 59, 116, 14, 110], ⟨247, true, (31301/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [86, 97, 60, 117, 5, 80, 34], ⟨279, false, (634231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [84, 19, 114, 62, 123, 45, 113], ⟨236, true, (2979/25000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (2979/25000)⟩, ⟨279, false, (634231/1000000)⟩, ⟨247, true, (31301/250000)⟩, ⟨567, true, (28171/250000)⟩, ⟨169, true, (47593/500000)⟩, ⟨367, true, (26843/200000)⟩, ⟨346, true, (85689/500000)⟩, ⟨29, true, (55371/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨236, true, (2979/25000)⟩, ⟨279, false, (634231/1000000)⟩, ⟨247, true, (31301/250000)⟩, ⟨567, true, (28171/250000)⟩, ⟨169, true, (47593/500000)⟩, ⟨367, true, (26843/200000)⟩, ⟨346, true, (85689/500000)⟩, ⟨28, true, (67883/500000)⟩, ⟨248, true, (106371/1000000)⟩, ⟨146, true, (343091/1000000)⟩, ⟨289, true, (48891/125000)⟩, ⟨258, true, (377087/1000000)⟩, ⟨125, true, (190833/500000)⟩, ⟨239, true, (317577/1000000)⟩, ⟨48, true, (163391/500000)⟩, ⟨347, true, (52687/500000)⟩, ⟨389, true, (181601/1000000)⟩, ⟨257, true, (130641/1000000)⟩, ⟨356, true, (87827/500000)⟩, ⟨369, true, (13221/125000)⟩, ⟨167, true, (157091/1000000)⟩, ⟨268, true, (17719/125000)⟩, ⟨149, true, (1528/15625)⟩, ⟨38, true, (128093/1000000)⟩, ⟨129, true, (1528/15625)⟩, ⟨246, true, (133739/1000000)⟩, ⟨234, true, (115321/1000000)⟩, ⟨469, true, (86053/250000)⟩, ⟨358, true, (321281/1000000)⟩, ⟨259, true, (381687/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨14, true, (403167/1000000)⟩, ⟨378, true, (135281/1000000)⟩, ⟨267, true, (105539/1000000)⟩, ⟨679, true, (39553/250000)⟩, ⟨279, true, (384669/1000000)⟩, ⟨127, true, (189349/500000)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 21, 23, 24, 25, 26, 27, 29, 33, 34, 36, 37, 38, 40, 41, 42, 46, 48, 54, 55, 57, 58, 59, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 9, 75, 25, 29, 65, 60], ⟨569, true, (103001/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 65, 37, 3, 30, 66, 61], ⟨579, true, (123631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 29, 76, 27, 90, 33, 84], ⟨16, true, (12591/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 64, 38, 5, 91, 34, 85], ⟨17, true, (229123/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [49, 3, 78, 80, 83, 32, 20], ⟨368, true, (132137/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 39, 79, 38, 7, 82], ⟨246, true, (33461/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [49, 73, 76, 21, 36, 84, 18], ⟨127, true, (383541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 74, 77, 22, 20, 84, 36], ⟨279, true, (391811/1000000)⟩⟩]
def state27 : List Endpoint := [⟨279, true, (391811/1000000)⟩, ⟨127, true, (383541/1000000)⟩, ⟨246, true, (33461/250000)⟩, ⟨368, true, (132137/1000000)⟩, ⟨17, true, (229123/1000000)⟩, ⟨16, true, (12591/100000)⟩, ⟨579, true, (123631/1000000)⟩, ⟨569, true, (103001/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [51, 75, 78, 23, 27, 35, 7], ⟨679, true, (163959/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [50, 68, 41, 79, 32, 60], ⟨78, false, (545649/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [51, 69, 42, 80, 10, 86, 31], ⟨267, true, (4247/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [50, 14, 74, 78, 19, 22, 32], ⟨278, true, (155653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [51, 15, 75, 79, 84, 40, 7], ⟨378, true, (68027/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [50, 33, 76, 77, 62, 25, 89], ⟨257, false, (83473/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [52, 5, 75, 77, 40, 14, 27], ⟨237, true, (36219/250000)⟩⟩, ⟨.polynomial 54, [102, 100, 9], ⟨24, true, (79961/250000)⟩⟩]
def state28 : List Endpoint := [⟨24, true, (79961/250000)⟩, ⟨237, true, (36219/250000)⟩, ⟨257, false, (83473/200000)⟩, ⟨378, true, (68027/500000)⟩, ⟨278, true, (155653/1000000)⟩, ⟨267, true, (4247/40000)⟩, ⟨78, false, (545649/1000000)⟩, ⟨679, true, (163959/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [103, 97, 5], ⟨27, true, (11687/40000)⟩⟩, ⟨.polynomial 56, [103, 102, 23], ⟨34, true, (178689/500000)⟩⟩, ⟨.polynomial 57, [104, 15, 87], ⟨13, true, (31191/100000)⟩⟩, ⟨.polynomial 58, [105, 100, 24], ⟨37, true, (64043/200000)⟩⟩, ⟨.polynomial 79, [104, 16, 84], ⟨14, true, (415123/1000000)⟩⟩, ⟨.polynomial 60, [21, 96, 90], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 61, [22, 96, 41], ⟨239, true, (39741/125000)⟩⟩, ⟨.polynomial 62, [25, 40, 90], ⟨245, true, (69769/200000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (69769/200000)⟩, ⟨239, true, (39741/125000)⟩, ⟨123, true, (7629/25000)⟩, ⟨14, true, (415123/1000000)⟩, ⟨37, true, (64043/200000)⟩, ⟨13, true, (31191/100000)⟩, ⟨34, true, (178689/500000)⟩, ⟨27, true, (11687/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [41, 12, 83], ⟨258, true, (189647/500000)⟩⟩, ⟨.polynomial 64, [101, 99, 24], ⟨259, true, (196001/500000)⟩⟩, ⟨.polynomial 1, [96, 13, 85], ⟨358, true, (161027/500000)⟩⟩, ⟨.polynomial 66, [94, 90, 30], ⟨456, true, (74671/250000)⟩⟩, ⟨.polynomial 67, [91, 89, 19], ⟨469, true, (349959/1000000)⟩⟩, ⟨.polynomial 68, [69, 109, 112, 110, 19], ⟨56, true, (30641/200000)⟩⟩, ⟨.polynomial 4, [8, 38, 109, 108, 74], ⟨234, true, (57959/500000)⟩⟩, ⟨.polynomial 69, [33, 105, 108, 20, 32], ⟨246, true, (134539/1000000)⟩⟩]
def state30 : List Endpoint := [⟨246, true, (134539/1000000)⟩, ⟨234, true, (57959/500000)⟩, ⟨56, true, (30641/200000)⟩, ⟨469, true, (349959/1000000)⟩, ⟨456, true, (74671/250000)⟩, ⟨358, true, (161027/500000)⟩, ⟨259, true, (196001/500000)⟩, ⟨258, true, (189647/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [13, 92, 114, 103, 84], ⟨139, true, (26397/250000)⟩⟩, ⟨.polynomial 13, [40, 6, 116, 112, 79], ⟨38, true, (128991/1000000)⟩⟩, ⟨.polynomial 16, [51, 48, 93, 18, 9, 118, 88], ⟨278, true, (78051/500000)⟩⟩, ⟨.polynomial 18, [57, 122, 59, 120, 112, 32, 83], ⟨69, true, (60223/500000)⟩⟩, ⟨.polynomial 71, [121, 11, 116, 12, 50, 112, 93], ⟨468, true, (28437/200000)⟩⟩, ⟨.polynomial 23, [10, 124, 120, 37, 3, 113, 93], ⟨268, true, (142207/1000000)⟩⟩, ⟨.polynomial 24, [106, 112, 47, 12, 10, 62, 85], ⟨156, true, (3123/15625)⟩⟩, ⟨.polynomial 26, [48, 109, 102, 110, 103, 57, 82], ⟨167, true, (79031/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (79031/500000)⟩, ⟨156, true, (3123/15625)⟩, ⟨268, true, (142207/1000000)⟩, ⟨468, true, (28437/200000)⟩, ⟨69, true, (60223/500000)⟩, ⟨278, true, (78051/500000)⟩, ⟨38, true, (128991/1000000)⟩, ⟨139, true, (26397/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (79031/500000)⟩, ⟨156, true, (3123/15625)⟩, ⟨268, true, (142207/1000000)⟩, ⟨468, true, (28437/200000)⟩, ⟨69, true, (60223/500000)⟩, ⟨278, true, (78051/500000)⟩, ⟨38, true, (128991/1000000)⟩, ⟨139, true, (26397/250000)⟩, ⟨246, true, (134539/1000000)⟩, ⟨234, true, (57959/500000)⟩, ⟨56, true, (30641/200000)⟩, ⟨469, true, (349959/1000000)⟩, ⟨456, true, (74671/250000)⟩, ⟨358, true, (161027/500000)⟩, ⟨259, true, (196001/500000)⟩, ⟨245, true, (69769/200000)⟩, ⟨239, true, (39741/125000)⟩, ⟨123, true, (7629/25000)⟩, ⟨14, true, (415123/1000000)⟩, ⟨37, true, (64043/200000)⟩, ⟨34, true, (178689/500000)⟩, ⟨27, true, (11687/40000)⟩, ⟨237, true, (36219/250000)⟩, ⟨257, false, (83473/200000)⟩, ⟨378, true, (68027/500000)⟩, ⟨267, true, (4247/40000)⟩, ⟨78, false, (545649/1000000)⟩, ⟨679, true, (163959/1000000)⟩, ⟨279, true, (391811/1000000)⟩, ⟨127, true, (383541/1000000)⟩, ⟨17, true, (229123/1000000)⟩, ⟨16, true, (12591/100000)⟩, ⟨579, true, (123631/1000000)⟩, ⟨569, true, (103001/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨279, false, (634231/1000000)⟩, ⟨169, true, (47593/500000)⟩, ⟨346, true, (85689/500000)⟩, ⟨146, true, (343091/1000000)⟩, ⟨289, true, (48891/125000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 44, 46, 49, 50, 62, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 72, [40, 34, 41, 37, 82, 74, 53], ⟨369, true, (26513/250000)⟩⟩, ⟨.polynomial 74, [10, 2, 79, 82, 18, 13, 54], ⟨356, true, (35367/200000)⟩⟩, ⟨.polynomial 31, [11, 34, 84, 77, 18, 74, 49], ⟨257, true, (131231/1000000)⟩⟩, ⟨.polynomial 75, [87, 35, 42, 78, 19, 67, 26], ⟨389, true, (23193/125000)⟩⟩, ⟨.polynomial 80, [87, 36, 44, 1, 45, 76, 56], ⟨157, true, (122907/1000000)⟩⟩, ⟨.polynomial 76, [25, 69, 94, 18, 24, 76, 61], ⟨347, true, (106067/1000000)⟩⟩, ⟨.polynomial 32, [19, 37, 94, 80, 12, 7, 67], ⟨168, true, (74657/500000)⟩⟩, ⟨.polynomial 81, [22, 43, 77, 87, 21, 45, 59], ⟨156, true, (40239/200000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (40239/200000)⟩, ⟨168, true, (74657/500000)⟩, ⟨347, true, (106067/1000000)⟩, ⟨157, true, (122907/1000000)⟩, ⟨389, true, (23193/125000)⟩, ⟨257, true, (131231/1000000)⟩, ⟨356, true, (35367/200000)⟩, ⟨369, true, (26513/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [21, 12, 96, 7, 14, 41, 69], ⟨689, true, (158543/1000000)⟩⟩, ⟨.polynomial 35, [101, 99, 17], ⟨24, true, (320539/1000000)⟩⟩, ⟨.polynomial 39, [100, 95, 13], ⟨48, true, (65637/200000)⟩⟩, ⟨.polynomial 41, [45, 90, 10], ⟨239, true, (79553/250000)⟩⟩, ⟨.polynomial 43, [93, 92, 4], ⟨125, true, (77439/200000)⟩⟩, ⟨.polynomial 45, [10, 18, 77], ⟨258, true, (380333/1000000)⟩⟩, ⟨.polynomial 47, [16, 93, 5], ⟨289, true, (63/160)⟩⟩, ⟨.polynomial 77, [9, 90, 87], ⟨345, true, (292067/1000000)⟩⟩]
def state33 : List Endpoint := [⟨345, true, (292067/1000000)⟩, ⟨289, true, (63/160)⟩, ⟨258, true, (380333/1000000)⟩, ⟨125, true, (77439/200000)⟩, ⟨239, true, (79553/250000)⟩, ⟨48, true, (65637/200000)⟩, ⟨24, true, (320539/1000000)⟩, ⟨689, true, (158543/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [85, 84, 16], ⟨146, true, (172031/500000)⟩⟩, ⟨.polynomial 51, [6, 80], ⟨248, true, (26707/250000)⟩⟩, ⟨.polynomial 52, [39, 44], ⟨28, true, (68167/500000)⟩⟩, ⟨.polynomial 78, [40, 54], ⟨29, true, (55517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [82, 101, 30, 112, 40, 29, 4], ⟨346, true, (43051/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [83, 102, 31, 113, 40, 43, 96], ⟨367, true, (67571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 20, 32, 113, 109, 29, 87], ⟨169, true, (119/1250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [83, 97, 54, 114, 68, 98, 18], ⟨567, true, (5649/50000)⟩⟩]
def state34 : List Endpoint := [⟨567, true, (5649/50000)⟩, ⟨169, true, (119/1250)⟩, ⟨367, true, (67571/500000)⟩, ⟨346, true, (43051/250000)⟩, ⟨29, true, (55517/500000)⟩, ⟨28, true, (68167/500000)⟩, ⟨248, true, (26707/250000)⟩, ⟨146, true, (172031/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [82, 93, 54, 113, 14, 107], ⟨247, true, (125303/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [83, 94, 55, 114, 5, 77, 66], ⟨279, false, (126839/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 19, 111, 57, 120, 43, 110], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [80, 10, 107, 35, 41, 97, 92], ⟨569, true, (210371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 97, 57, 3, 42, 98, 93], ⟨579, true, (4989/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 40, 108, 37, 122, 47, 116], ⟨16, true, (63589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [82, 96, 58, 5, 123, 48, 117], ⟨17, true, (47399/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [81, 3, 110, 112, 115, 44, 27], ⟨368, true, (132719/1000000)⟩⟩]
def state35 : List Endpoint := [⟨368, true, (132719/1000000)⟩, ⟨17, true, (47399/200000)⟩, ⟨16, true, (63589/500000)⟩, ⟨579, true, (4989/40000)⟩, ⟨569, true, (210371/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨279, false, (126839/200000)⟩, ⟨247, true, (125303/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨368, true, (132719/1000000)⟩, ⟨17, true, (47399/200000)⟩, ⟨16, true, (63589/500000)⟩, ⟨579, true, (4989/40000)⟩, ⟨569, true, (210371/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨279, false, (126839/200000)⟩, ⟨247, true, (125303/1000000)⟩, ⟨567, true, (5649/50000)⟩, ⟨169, true, (119/1250)⟩, ⟨367, true, (67571/500000)⟩, ⟨346, true, (43051/250000)⟩, ⟨28, true, (68167/500000)⟩, ⟨248, true, (26707/250000)⟩, ⟨146, true, (172031/500000)⟩, ⟨289, true, (63/160)⟩, ⟨258, true, (380333/1000000)⟩, ⟨125, true, (77439/200000)⟩, ⟨239, true, (79553/250000)⟩, ⟨48, true, (65637/200000)⟩, ⟨347, true, (106067/1000000)⟩, ⟨257, true, (131231/1000000)⟩, ⟨356, true, (35367/200000)⟩, ⟨369, true, (26513/250000)⟩, ⟨167, true, (79031/500000)⟩, ⟨268, true, (142207/1000000)⟩, ⟨38, true, (128991/1000000)⟩, ⟨234, true, (57959/500000)⟩, ⟨469, true, (349959/1000000)⟩, ⟨358, true, (161027/500000)⟩, ⟨259, true, (196001/500000)⟩, ⟨123, true, (7629/25000)⟩, ⟨378, true, (68027/500000)⟩, ⟨267, true, (4247/40000)⟩, ⟨679, true, (163959/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 26, 29, 30, 31, 32, 34, 38, 41, 43, 45, 46, 49, 56, 57, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 34, 74, 33, 7, 77], ⟨246, true, (67281/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [44, 68, 71, 21, 32, 79, 18], ⟨127, true, (76981/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 69, 72, 22, 20, 79, 32], ⟨279, true, (78849/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [46, 70, 73, 23, 26, 31, 7], ⟨679, true, (166039/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [45, 63, 36, 74, 30, 55], ⟨78, false, (545491/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [46, 64, 37, 75, 10, 81, 30], ⟨267, true, (106263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [45, 14, 69, 73, 19, 22, 31], ⟨278, true, (78279/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [46, 15, 70, 74, 79, 36, 7], ⟨378, true, (8517/62500)⟩⟩]
def state36 : List Endpoint := [⟨378, true, (8517/62500)⟩, ⟨278, true, (78279/500000)⟩, ⟨267, true, (106263/1000000)⟩, ⟨78, false, (545491/1000000)⟩, ⟨679, true, (166039/1000000)⟩, ⟨279, true, (78849/200000)⟩, ⟨127, true, (76981/200000)⟩, ⟨246, true, (67281/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [45, 32, 71, 72, 57, 25, 84], ⟨257, false, (416553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [47, 5, 70, 72, 36, 14, 27], ⟨237, true, (145399/1000000)⟩⟩, ⟨.polynomial 54, [97, 95, 9], ⟨24, true, (160281/500000)⟩⟩, ⟨.polynomial 55, [98, 92, 5], ⟨27, true, (292263/1000000)⟩⟩, ⟨.polynomial 56, [98, 97, 23], ⟨34, true, (89551/250000)⟩⟩, ⟨.polynomial 57, [99, 15, 82], ⟨13, true, (156589/500000)⟩⟩, ⟨.polynomial 58, [100, 95, 24], ⟨37, true, (160571/500000)⟩⟩, ⟨.polynomial 79, [99, 16, 79], ⟨14, true, (84599/200000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (84599/200000)⟩, ⟨37, true, (160571/500000)⟩, ⟨13, true, (156589/500000)⟩, ⟨34, true, (89551/250000)⟩, ⟨27, true, (292263/1000000)⟩, ⟨24, true, (160281/500000)⟩, ⟨237, true, (145399/1000000)⟩, ⟨257, false, (416553/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [21, 91, 85], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 61, [22, 91, 40], ⟨239, true, (63651/200000)⟩⟩, ⟨.polynomial 62, [25, 39, 85], ⟨245, true, (174767/500000)⟩⟩, ⟨.polynomial 63, [40, 12, 78], ⟨258, true, (380789/1000000)⟩⟩, ⟨.polynomial 64, [96, 94, 24], ⟨259, true, (396371/1000000)⟩⟩, ⟨.polynomial 1, [91, 13, 80], ⟨358, true, (10071/31250)⟩⟩, ⟨.polynomial 66, [89, 85, 30], ⟨456, true, (14949/50000)⟩⟩, ⟨.polynomial 67, [86, 84, 19], ⟨469, true, (352039/1000000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (352039/1000000)⟩, ⟨456, true, (14949/50000)⟩, ⟨358, true, (10071/31250)⟩, ⟨259, true, (396371/1000000)⟩, ⟨258, true, (380789/1000000)⟩, ⟨245, true, (174767/500000)⟩, ⟨239, true, (63651/200000)⟩, ⟨123, true, (305203/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 68, [64, 104, 107, 105, 19], ⟨56, true, (153249/1000000)⟩⟩, ⟨.polynomial 4, [8, 38, 104, 103, 69], ⟨234, true, (11609/100000)⟩⟩, ⟨.polynomial 69, [33, 100, 103, 20, 32], ⟨246, true, (67329/500000)⟩⟩, ⟨.polynomial 12, [13, 87, 109, 98, 79], ⟨139, true, (105767/1000000)⟩⟩, ⟨.polynomial 13, [40, 6, 111, 107, 74], ⟨38, true, (32311/250000)⟩⟩, ⟨.polynomial 16, [50, 48, 88, 18, 9, 113, 83], ⟨278, true, (156947/1000000)⟩⟩, ⟨.polynomial 18, [65, 117, 66, 115, 107, 32, 78], ⟨69, true, (2429/20000)⟩⟩, ⟨.polynomial 71, [116, 11, 111, 12, 50, 107, 88], ⟨468, true, (35667/250000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (35667/250000)⟩, ⟨69, true, (2429/20000)⟩, ⟨278, true, (156947/1000000)⟩, ⟨38, true, (32311/250000)⟩, ⟨139, true, (105767/1000000)⟩, ⟨246, true, (67329/500000)⟩, ⟨234, true, (11609/100000)⟩, ⟨56, true, (153249/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [10, 119, 115, 37, 3, 108, 88], ⟨268, true, (142291/1000000)⟩⟩, ⟨.polynomial 24, [101, 107, 47, 12, 10, 69, 80], ⟨156, true, (40411/200000)⟩⟩, ⟨.polynomial 26, [48, 104, 97, 105, 98, 56, 77], ⟨167, true, (79209/500000)⟩⟩, ⟨.polynomial 72, [70, 40, 71, 46, 112, 104, 83], ⟨369, true, (106149/1000000)⟩⟩, ⟨.polynomial 74, [10, 2, 109, 112, 19, 13, 84], ⟨356, true, (177281/1000000)⟩⟩, ⟨.polynomial 31, [11, 40, 114, 107, 19, 104, 79], ⟨257, true, (131447/1000000)⟩⟩, ⟨.polynomial 75, [117, 41, 53, 108, 20, 97, 29], ⟨389, true, (186809/1000000)⟩⟩, ⟨.polynomial 80, [117, 42, 74, 1, 75, 106, 86], ⟨157, true, (61899/500000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (61899/500000)⟩, ⟨389, true, (186809/1000000)⟩, ⟨257, true, (131447/1000000)⟩, ⟨356, true, (177281/1000000)⟩, ⟨369, true, (106149/1000000)⟩, ⟨167, true, (79209/500000)⟩, ⟨156, true, (40411/200000)⟩, ⟨268, true, (142291/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨157, true, (61899/500000)⟩, ⟨389, true, (186809/1000000)⟩, ⟨257, true, (131447/1000000)⟩, ⟨356, true, (177281/1000000)⟩, ⟨369, true, (106149/1000000)⟩, ⟨167, true, (79209/500000)⟩, ⟨156, true, (40411/200000)⟩, ⟨268, true, (142291/1000000)⟩, ⟨468, true, (35667/250000)⟩, ⟨69, true, (2429/20000)⟩, ⟨278, true, (156947/1000000)⟩, ⟨38, true, (32311/250000)⟩, ⟨139, true, (105767/1000000)⟩, ⟨246, true, (67329/500000)⟩, ⟨234, true, (11609/100000)⟩, ⟨56, true, (153249/1000000)⟩, ⟨469, true, (352039/1000000)⟩, ⟨358, true, (10071/31250)⟩, ⟨259, true, (396371/1000000)⟩, ⟨245, true, (174767/500000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨14, true, (84599/200000)⟩, ⟨37, true, (160571/500000)⟩, ⟨34, true, (89551/250000)⟩, ⟨27, true, (292263/1000000)⟩, ⟨237, true, (145399/1000000)⟩, ⟨378, true, (8517/62500)⟩, ⟨267, true, (106263/1000000)⟩, ⟨78, false, (545491/1000000)⟩, ⟨679, true, (166039/1000000)⟩, ⟨279, true, (78849/200000)⟩, ⟨127, true, (76981/200000)⟩, ⟨17, true, (47399/200000)⟩, ⟨16, true, (63589/500000)⟩, ⟨569, true, (210371/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨279, false, (126839/200000)⟩, ⟨169, true, (119/1250)⟩, ⟨146, true, (172031/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 27, 28, 30, 32, 34, 35, 36, 37, 38, 41, 42, 44, 45, 46, 49, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 76, [23, 63, 87, 17, 22, 70, 55], ⟨347, true, (26569/250000)⟩⟩, ⟨.polynomial 32, [18, 34, 87, 73, 12, 7, 61], ⟨168, true, (150191/1000000)⟩⟩, ⟨.polynomial 81, [21, 39, 71, 80, 20, 40, 53], ⟨156, true, (8137/40000)⟩⟩, ⟨.polynomial 34, [20, 12, 89, 7, 14, 37, 63], ⟨689, true, (159723/1000000)⟩⟩, ⟨.polynomial 35, [94, 92, 17], ⟨24, true, (160329/500000)⟩⟩, ⟨.polynomial 39, [93, 88, 13], ⟨48, true, (82167/250000)⟩⟩, ⟨.polynomial 41, [41, 83, 10], ⟨239, true, (19897/62500)⟩⟩, ⟨.polynomial 43, [86, 85, 4], ⟨125, true, (15577/40000)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (15577/40000)⟩, ⟨239, true, (19897/62500)⟩, ⟨48, true, (82167/250000)⟩, ⟨24, true, (160329/500000)⟩, ⟨689, true, (159723/1000000)⟩, ⟨156, true, (8137/40000)⟩, ⟨168, true, (150191/1000000)⟩, ⟨347, true, (26569/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [10, 18, 71], ⟨258, true, (190697/500000)⟩⟩, ⟨.polynomial 47, [16, 86, 5], ⟨289, true, (197507/500000)⟩⟩, ⟨.polynomial 77, [9, 83, 81], ⟨345, true, (73069/250000)⟩⟩, ⟨.polynomial 49, [79, 78, 16], ⟨146, true, (172209/500000)⟩⟩, ⟨.polynomial 51, [6, 74], ⟨248, true, (21397/200000)⟩⟩, ⟨.polynomial 52, [37, 41], ⟨28, true, (6821/50000)⟩⟩, ⟨.polynomial 78, [38, 50], ⟨29, true, (55539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [76, 94, 30, 105, 38, 29, 4], ⟨346, true, (172469/1000000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (172469/1000000)⟩, ⟨29, true, (55539/500000)⟩, ⟨28, true, (6821/50000)⟩, ⟨248, true, (21397/200000)⟩, ⟨146, true, (172209/500000)⟩, ⟨345, true, (73069/250000)⟩, ⟨289, true, (197507/500000)⟩, ⟨258, true, (190697/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [77, 95, 31, 106, 38, 41, 89], ⟨367, true, (135387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 20, 32, 106, 102, 29, 81], ⟨169, true, (1488/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [77, 90, 51, 107, 62, 91, 18], ⟨567, true, (22621/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [76, 87, 51, 106, 14, 100], ⟨247, true, (62659/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [77, 88, 52, 107, 5, 71, 60], ⟨279, false, (634189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 19, 104, 54, 113, 41, 103], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 10, 100, 35, 40, 91, 86], ⟨569, true, (212209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 91, 54, 3, 41, 92, 87], ⟨579, true, (125189/1000000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (125189/1000000)⟩, ⟨569, true, (212209/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨279, false, (634189/1000000)⟩, ⟨247, true, (62659/500000)⟩, ⟨567, true, (22621/200000)⟩, ⟨169, true, (1488/15625)⟩, ⟨367, true, (135387/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 40, 101, 37, 115, 45, 109], ⟨16, true, (128013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 90, 55, 5, 116, 46, 110], ⟨17, true, (24143/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [75, 3, 103, 105, 108, 43, 27], ⟨368, true, (132903/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 56, 104, 54, 7, 107], ⟨246, true, (134661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [75, 99, 101, 27, 48, 109, 20], ⟨127, true, (48173/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [76, 100, 102, 28, 22, 109, 47], ⟨279, true, (98797/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [77, 101, 103, 29, 34, 46, 7], ⟨679, true, (10427/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [76, 94, 57, 104, 42, 86], ⟨78, false, (545447/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, false, (545447/1000000)⟩, ⟨679, true, (10427/62500)⟩, ⟨279, true, (98797/250000)⟩, ⟨127, true, (48173/125000)⟩, ⟨246, true, (134661/1000000)⟩, ⟨368, true, (132903/1000000)⟩, ⟨17, true, (24143/100000)⟩, ⟨16, true, (128013/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨78, false, (545447/1000000)⟩, ⟨679, true, (10427/62500)⟩, ⟨279, true, (98797/250000)⟩, ⟨127, true, (48173/125000)⟩, ⟨246, true, (134661/1000000)⟩, ⟨368, true, (132903/1000000)⟩, ⟨17, true, (24143/100000)⟩, ⟨16, true, (128013/1000000)⟩, ⟨579, true, (125189/1000000)⟩, ⟨569, true, (212209/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨279, false, (634189/1000000)⟩, ⟨247, true, (62659/500000)⟩, ⟨567, true, (22621/200000)⟩, ⟨169, true, (1488/15625)⟩, ⟨367, true, (135387/1000000)⟩, ⟨346, true, (172469/1000000)⟩, ⟨28, true, (6821/50000)⟩, ⟨248, true, (21397/200000)⟩, ⟨146, true, (172209/500000)⟩, ⟨289, true, (197507/500000)⟩, ⟨258, true, (190697/500000)⟩, ⟨125, true, (15577/40000)⟩, ⟨239, true, (19897/62500)⟩, ⟨48, true, (82167/250000)⟩, ⟨156, true, (8137/40000)⟩, ⟨257, true, (131447/1000000)⟩, ⟨356, true, (177281/1000000)⟩, ⟨369, true, (106149/1000000)⟩, ⟨167, true, (79209/500000)⟩, ⟨268, true, (142291/1000000)⟩, ⟨234, true, (11609/100000)⟩, ⟨358, true, (10071/31250)⟩, ⟨378, true, (8517/62500)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 29, 34, 35, 36, 37, 39, 46, 49, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [40, 58, 33, 68, 10, 74, 30], ⟨267, true, (53139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [39, 14, 63, 67, 71, 33, 6], ⟨378, true, (136337/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [38, 31, 64, 65, 50, 24, 76], ⟨257, false, (16649/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [40, 4, 63, 65, 34, 13, 26], ⟨237, true, (145543/1000000)⟩⟩, ⟨.polynomial 54, [89, 87, 8], ⟨24, true, (320661/1000000)⟩⟩, ⟨.polynomial 55, [90, 84, 4], ⟨27, true, (146139/500000)⟩⟩, ⟨.polynomial 56, [90, 89, 22], ⟨34, true, (358469/1000000)⟩⟩, ⟨.polynomial 57, [91, 14, 74], ⟨13, true, (314013/1000000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (314013/1000000)⟩, ⟨34, true, (358469/1000000)⟩, ⟨27, true, (146139/500000)⟩, ⟨24, true, (320661/1000000)⟩, ⟨237, true, (145543/1000000)⟩, ⟨257, false, (16649/40000)⟩, ⟨378, true, (136337/1000000)⟩, ⟨267, true, (53139/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [92, 87, 23], ⟨37, true, (321387/1000000)⟩⟩, ⟨.polynomial 79, [91, 15, 72], ⟨14, true, (42743/100000)⟩⟩, ⟨.polynomial 60, [20, 83, 77], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 61, [21, 83, 39], ⟨239, true, (318357/1000000)⟩⟩, ⟨.polynomial 62, [24, 38, 78], ⟨245, true, (69953/200000)⟩⟩, ⟨.polynomial 64, [87, 85, 22], ⟨259, true, (398209/1000000)⟩⟩, ⟨.polynomial 1, [82, 12, 72], ⟨358, true, (322337/1000000)⟩⟩, ⟨.polynomial 66, [81, 77, 28], ⟨456, true, (59821/200000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (59821/200000)⟩, ⟨358, true, (322337/1000000)⟩, ⟨259, true, (398209/1000000)⟩, ⟨245, true, (69953/200000)⟩, ⟨239, true, (318357/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨14, true, (42743/100000)⟩, ⟨37, true, (321387/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [78, 76, 17], ⟨469, true, (5513/15625)⟩⟩, ⟨.polynomial 68, [56, 95, 98, 96, 17], ⟨56, true, (76631/500000)⟩⟩, ⟨.polynomial 4, [7, 36, 95, 94, 61], ⟨234, true, (29037/250000)⟩⟩, ⟨.polynomial 69, [31, 91, 94, 18, 30], ⟨246, true, (67339/500000)⟩⟩, ⟨.polynomial 12, [12, 79, 100, 89, 71], ⟨139, true, (21177/200000)⟩⟩, ⟨.polynomial 13, [38, 6, 102, 98, 66], ⟨38, true, (129287/1000000)⟩⟩, ⟨.polynomial 16, [48, 46, 80, 17, 43, 104, 75], ⟨278, true, (157237/1000000)⟩⟩, ⟨.polynomial 18, [57, 108, 58, 106, 98, 30, 70], ⟨69, true, (122111/1000000)⟩⟩]
def state47 : List Endpoint := [⟨69, true, (122111/1000000)⟩, ⟨278, true, (157237/1000000)⟩, ⟨38, true, (129287/1000000)⟩, ⟨139, true, (21177/200000)⟩, ⟨246, true, (67339/500000)⟩, ⟨234, true, (29037/250000)⟩, ⟨56, true, (76631/500000)⟩, ⟨469, true, (5513/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [107, 45, 102, 11, 48, 98, 80], ⟨468, true, (71423/500000)⟩⟩, ⟨.polynomial 23, [10, 110, 106, 35, 3, 99, 80], ⟨268, true, (142307/1000000)⟩⟩, ⟨.polynomial 26, [45, 94, 88, 95, 89, 53, 68], ⟨167, true, (3171/20000)⟩⟩, ⟨.polynomial 72, [61, 37, 62, 43, 102, 94, 74], ⟨369, true, (106179/1000000)⟩⟩, ⟨.polynomial 74, [9, 53, 99, 102, 17, 12, 75], ⟨356, true, (177521/1000000)⟩⟩, ⟨.polynomial 31, [10, 37, 104, 97, 17, 95, 70], ⟨257, true, (32883/250000)⟩⟩, ⟨.polynomial 75, [107, 38, 50, 98, 18, 88, 27], ⟨389, true, (37473/200000)⟩⟩, ⟨.polynomial 80, [107, 39, 65, 1, 66, 97, 77], ⟨157, true, (62087/500000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (62087/500000)⟩, ⟨389, true, (37473/200000)⟩, ⟨257, true, (32883/250000)⟩, ⟨356, true, (177521/1000000)⟩, ⟨369, true, (106179/1000000)⟩, ⟨167, true, (3171/20000)⟩, ⟨268, true, (142307/1000000)⟩, ⟨468, true, (71423/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 76, [25, 90, 114, 17, 23, 97, 82], ⟨347, true, (106337/1000000)⟩⟩, ⟨.polynomial 32, [18, 40, 114, 100, 11, 58, 88], ⟨168, true, (471/3125)⟩⟩, ⟨.polynomial 81, [21, 48, 98, 107, 20, 53, 80], ⟨156, true, (102173/500000)⟩⟩, ⟨.polynomial 34, [20, 11, 116, 7, 13, 44, 90], ⟨689, true, (4007/25000)⟩⟩, ⟨.polynomial 35, [121, 119, 16], ⟨24, true, (160339/500000)⟩⟩, ⟨.polynomial 39, [120, 115, 12], ⟨48, true, (164423/500000)⟩⟩, ⟨.polynomial 41, [48, 110, 10], ⟨239, true, (318387/1000000)⟩⟩, ⟨.polynomial 43, [113, 112, 4], ⟨125, true, (195173/500000)⟩⟩]
def state49 : List Endpoint := [⟨125, true, (195173/500000)⟩, ⟨239, true, (318387/1000000)⟩, ⟨48, true, (164423/500000)⟩, ⟨24, true, (160339/500000)⟩, ⟨689, true, (4007/25000)⟩, ⟨156, true, (102173/500000)⟩, ⟨168, true, (471/3125)⟩, ⟨347, true, (106337/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨125, true, (195173/500000)⟩, ⟨239, true, (318387/1000000)⟩, ⟨48, true, (164423/500000)⟩, ⟨24, true, (160339/500000)⟩, ⟨689, true, (4007/25000)⟩, ⟨156, true, (102173/500000)⟩, ⟨168, true, (471/3125)⟩, ⟨347, true, (106337/1000000)⟩, ⟨157, true, (62087/500000)⟩, ⟨389, true, (37473/200000)⟩, ⟨257, true, (32883/250000)⟩, ⟨356, true, (177521/1000000)⟩, ⟨369, true, (106179/1000000)⟩, ⟨167, true, (3171/20000)⟩, ⟨268, true, (142307/1000000)⟩, ⟨278, true, (157237/1000000)⟩, ⟨38, true, (129287/1000000)⟩, ⟨139, true, (21177/200000)⟩, ⟨246, true, (67339/500000)⟩, ⟨234, true, (29037/250000)⟩, ⟨56, true, (76631/500000)⟩, ⟨469, true, (5513/15625)⟩, ⟨358, true, (322337/1000000)⟩, ⟨259, true, (398209/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨14, true, (42743/100000)⟩, ⟨37, true, (321387/1000000)⟩, ⟨34, true, (358469/1000000)⟩, ⟨27, true, (146139/500000)⟩, ⟨237, true, (145543/1000000)⟩, ⟨378, true, (136337/1000000)⟩, ⟨78, false, (545447/1000000)⟩, ⟨279, true, (98797/250000)⟩, ⟨127, true, (48173/125000)⟩, ⟨17, true, (24143/100000)⟩, ⟨16, true, (128013/1000000)⟩, ⟨279, false, (634189/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 30, 31, 33, 34, 36, 38, 40, 42, 43, 46, 47, 51, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 45, [10, 15, 61], ⟨258, true, (381769/1000000)⟩⟩, ⟨.polynomial 47, [15, 76, 5], ⟨289, true, (395587/1000000)⟩⟩, ⟨.polynomial 77, [9, 73, 71], ⟨345, true, (292337/1000000)⟩⟩, ⟨.polynomial 49, [69, 68, 16], ⟨146, true, (6891/20000)⟩⟩, ⟨.polynomial 51, [6, 64], ⟨248, true, (107043/1000000)⟩⟩, ⟨.polynomial 52, [33, 36], ⟨28, true, (3411/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [65, 83, 26, 94, 33, 25, 3], ⟨346, true, (34511/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [66, 84, 27, 95, 33, 36, 78], ⟨367, true, (135453/1000000)⟩⟩]
def state50 : List Endpoint := [⟨367, true, (135453/1000000)⟩, ⟨346, true, (34511/200000)⟩, ⟨28, true, (3411/25000)⟩, ⟨248, true, (107043/1000000)⟩, ⟨146, true, (6891/20000)⟩, ⟨345, true, (292337/1000000)⟩, ⟨289, true, (395587/1000000)⟩, ⟨258, true, (381769/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 19, 28, 95, 91, 25, 70], ⟨169, true, (95253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [66, 79, 44, 96, 51, 80, 17], ⟨567, true, (56579/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [65, 76, 44, 95, 13, 89], ⟨247, true, (3133/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 17, 92, 46, 101, 35, 91], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 8, 88, 30, 35, 79, 74], ⟨569, true, (212977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 79, 46, 2, 36, 80, 75], ⟨579, true, (15673/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 35, 89, 32, 103, 39, 97], ⟨16, true, (32121/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 78, 47, 4, 104, 40, 98], ⟨17, true, (48757/200000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (48757/200000)⟩, ⟨16, true, (32121/250000)⟩, ⟨579, true, (15673/125000)⟩, ⟨569, true, (212977/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨247, true, (3133/25000)⟩, ⟨567, true, (56579/500000)⟩, ⟨169, true, (95253/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [63, 3, 91, 93, 96, 38, 25], ⟨368, true, (132979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [62, 86, 88, 24, 41, 96, 17], ⟨127, true, (385571/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [63, 87, 89, 25, 19, 96, 41], ⟨279, true, (197783/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [64, 88, 90, 26, 31, 40, 6], ⟨679, true, (167139/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [63, 81, 50, 91, 36, 73], ⟨78, false, (545439/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [64, 82, 51, 92, 9, 98, 35], ⟨267, true, (106281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [63, 12, 87, 91, 95, 44, 5], ⟨378, true, (3409/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [62, 36, 88, 89, 74, 23, 100], ⟨257, false, (416089/1000000)⟩⟩]
def state52 : List Endpoint := [⟨257, false, (416089/1000000)⟩, ⟨378, true, (3409/25000)⟩, ⟨267, true, (106281/1000000)⟩, ⟨78, false, (545439/1000000)⟩, ⟨679, true, (167139/1000000)⟩, ⟨279, true, (197783/500000)⟩, ⟨127, true, (385571/1000000)⟩, ⟨368, true, (132979/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [64, 4, 87, 89, 43, 12, 25], ⟨237, true, (145589/1000000)⟩⟩, ⟨.polynomial 55, [113, 107, 3], ⟨27, true, (292281/1000000)⟩⟩, ⟨.polynomial 56, [113, 112, 19], ⟨34, true, (71711/200000)⟩⟩, ⟨.polynomial 57, [114, 12, 97], ⟨13, true, (78621/250000)⟩⟩, ⟨.polynomial 58, [115, 110, 20], ⟨37, true, (321453/1000000)⟩⟩, ⟨.polynomial 79, [114, 13, 95], ⟨14, true, (85957/200000)⟩⟩, ⟨.polynomial 60, [18, 106, 100], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 61, [19, 106, 43], ⟨239, true, (79597/250000)⟩⟩]
def state53 : List Endpoint := [⟨239, true, (79597/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨14, true, (85957/200000)⟩, ⟨37, true, (321453/1000000)⟩, ⟨13, true, (78621/250000)⟩, ⟨34, true, (71711/200000)⟩, ⟨27, true, (292281/1000000)⟩, ⟨237, true, (145589/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨239, true, (79597/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨14, true, (85957/200000)⟩, ⟨37, true, (321453/1000000)⟩, ⟨13, true, (78621/250000)⟩, ⟨34, true, (71711/200000)⟩, ⟨27, true, (292281/1000000)⟩, ⟨237, true, (145589/1000000)⟩, ⟨257, false, (416089/1000000)⟩, ⟨378, true, (3409/25000)⟩, ⟨267, true, (106281/1000000)⟩, ⟨78, false, (545439/1000000)⟩, ⟨679, true, (167139/1000000)⟩, ⟨279, true, (197783/500000)⟩, ⟨127, true, (385571/1000000)⟩, ⟨17, true, (48757/200000)⟩, ⟨16, true, (32121/250000)⟩, ⟨579, true, (15673/125000)⟩, ⟨569, true, (212977/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨247, true, (3133/25000)⟩, ⟨567, true, (56579/500000)⟩, ⟨169, true, (95253/1000000)⟩, ⟨346, true, (34511/200000)⟩, ⟨28, true, (3411/25000)⟩, ⟨248, true, (107043/1000000)⟩, ⟨146, true, (6891/20000)⟩, ⟨289, true, (395587/1000000)⟩, ⟨258, true, (381769/1000000)⟩, ⟨48, true, (164423/500000)⟩, ⟨24, true, (160339/500000)⟩, ⟨156, true, (102173/500000)⟩, ⟨257, true, (32883/250000)⟩, ⟨356, true, (177521/1000000)⟩, ⟨279, false, (634189/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 34, 35, 37, 42, 43, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 62, [20, 32, 66], ⟨245, true, (87463/250000)⟩⟩, ⟨.polynomial 64, [75, 73, 19], ⟨259, true, (398977/1000000)⟩⟩, ⟨.polynomial 1, [70, 11, 60], ⟨358, true, (8059/25000)⟩⟩, ⟨.polynomial 66, [69, 65, 24], ⟨456, true, (149579/500000)⟩⟩, ⟨.polynomial 67, [66, 64, 16], ⟨469, true, (353139/1000000)⟩⟩, ⟨.polynomial 68, [45, 83, 86, 84, 16], ⟨56, true, (9579/62500)⟩⟩, ⟨.polynomial 4, [7, 31, 83, 82, 50], ⟨234, true, (116169/1000000)⟩⟩, ⟨.polynomial 69, [27, 79, 82, 17, 41], ⟨246, true, (134681/1000000)⟩⟩]
def state54 : List Endpoint := [⟨246, true, (134681/1000000)⟩, ⟨234, true, (116169/1000000)⟩, ⟨56, true, (9579/62500)⟩, ⟨469, true, (353139/1000000)⟩, ⟨456, true, (149579/500000)⟩, ⟨358, true, (8059/25000)⟩, ⟨259, true, (398977/1000000)⟩, ⟨245, true, (87463/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 12, [12, 67, 88, 77, 59], ⟨139, true, (105951/1000000)⟩⟩, ⟨.polynomial 13, [33, 6, 90, 86, 55], ⟨38, true, (129299/1000000)⟩⟩, ⟨.polynomial 16, [42, 39, 68, 40, 38, 92, 63], ⟨278, true, (39341/250000)⟩⟩, ⟨.polynomial 18, [46, 96, 47, 94, 86, 27, 59], ⟨69, true, (30621/250000)⟩⟩, ⟨.polynomial 71, [95, 40, 90, 11, 41, 86, 68], ⟨468, true, (35733/250000)⟩⟩, ⟨.polynomial 23, [10, 98, 94, 32, 3, 87, 68], ⟨268, true, (142311/1000000)⟩⟩, ⟨.polynomial 26, [40, 82, 76, 83, 77, 47, 57], ⟨167, true, (39653/250000)⟩⟩, ⟨.polynomial 72, [50, 34, 51, 38, 90, 82, 63], ⟨369, true, (106189/1000000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (106189/1000000)⟩, ⟨167, true, (39653/250000)⟩, ⟨268, true, (142311/1000000)⟩, ⟨468, true, (35733/250000)⟩, ⟨69, true, (30621/250000)⟩, ⟨278, true, (39341/250000)⟩, ⟨38, true, (129299/1000000)⟩, ⟨139, true, (105951/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 74, [9, 47, 87, 90, 17, 12, 64], ⟨356, true, (177667/1000000)⟩⟩, ⟨.polynomial 31, [10, 34, 92, 85, 17, 83, 59], ⟨257, true, (131567/1000000)⟩⟩, ⟨.polynomial 75, [95, 35, 45, 86, 18, 76, 26], ⟨389, true, (37521/200000)⟩⟩, ⟨.polynomial 80, [95, 36, 54, 1, 55, 85, 66], ⟨157, true, (124333/1000000)⟩⟩, ⟨.polynomial 76, [25, 78, 102, 17, 23, 85, 70], ⟨347, true, (21271/200000)⟩⟩, ⟨.polynomial 81, [20, 43, 85, 94, 19, 47, 68], ⟨156, true, (8189/40000)⟩⟩, ⟨.polynomial 34, [19, 10, 103, 6, 12, 40, 77], ⟨689, true, (32109/200000)⟩⟩, ⟨.polynomial 35, [108, 106, 15], ⟨24, true, (320681/1000000)⟩⟩]
def state56 : List Endpoint := [⟨24, true, (320681/1000000)⟩, ⟨689, true, (32109/200000)⟩, ⟨156, true, (8189/40000)⟩, ⟨347, true, (21271/200000)⟩, ⟨157, true, (124333/1000000)⟩, ⟨389, true, (37521/200000)⟩, ⟨257, true, (131567/1000000)⟩, ⟨356, true, (177667/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 39, [107, 102, 11], ⟨48, true, (82233/250000)⟩⟩, ⟨.polynomial 41, [44, 97, 9], ⟨239, true, (159199/500000)⟩⟩, ⟨.polynomial 43, [100, 99, 4], ⟨125, true, (15629/40000)⟩⟩, ⟨.polynomial 45, [9, 16, 85], ⟨258, true, (381931/1000000)⟩⟩, ⟨.polynomial 47, [14, 100, 5], ⟨289, true, (24741/62500)⟩⟩, ⟨.polynomial 77, [8, 97, 95], ⟨345, true, (58471/200000)⟩⟩, ⟨.polynomial 49, [93, 92, 15], ⟨146, true, (86153/250000)⟩⟩, ⟨.polynomial 51, [6, 88], ⟨248, true, (107071/1000000)⟩⟩]
def state57 : List Endpoint := [⟨248, true, (107071/1000000)⟩, ⟨146, true, (86153/250000)⟩, ⟨345, true, (58471/200000)⟩, ⟨289, true, (24741/62500)⟩, ⟨258, true, (381931/1000000)⟩, ⟨125, true, (15629/40000)⟩, ⟨239, true, (159199/500000)⟩, ⟨48, true, (82233/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 52, [38, 43], ⟨28, true, (136443/1000000)⟩⟩, ⟨.polynomial 78, [39, 67], ⟨29, true, (111087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [90, 108, 28, 119, 39, 27, 4], ⟨346, true, (34517/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [91, 109, 29, 120, 38, 42, 103], ⟨367, true, (8467/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 19, 30, 120, 116, 27, 95], ⟨169, true, (2977/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [91, 104, 53, 121, 77, 105, 17], ⟨567, true, (113181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [90, 101, 53, 120, 14, 114], ⟨247, true, (125321/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [91, 102, 54, 121, 5, 86, 75], ⟨279, false, (158547/250000)⟩⟩]
def state58 : List Endpoint := [⟨279, false, (158547/250000)⟩, ⟨247, true, (125321/1000000)⟩, ⟨567, true, (113181/1000000)⟩, ⟨169, true, (2977/31250)⟩, ⟨367, true, (8467/62500)⟩, ⟨346, true, (34517/200000)⟩, ⟨29, true, (111087/1000000)⟩, ⟨28, true, (136443/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨279, false, (158547/250000)⟩, ⟨247, true, (125321/1000000)⟩, ⟨567, true, (113181/1000000)⟩, ⟨169, true, (2977/31250)⟩, ⟨367, true, (8467/62500)⟩, ⟨346, true, (34517/200000)⟩, ⟨28, true, (136443/1000000)⟩, ⟨248, true, (107071/1000000)⟩, ⟨146, true, (86153/250000)⟩, ⟨289, true, (24741/62500)⟩, ⟨258, true, (381931/1000000)⟩, ⟨125, true, (15629/40000)⟩, ⟨239, true, (159199/500000)⟩, ⟨48, true, (82233/250000)⟩, ⟨156, true, (8189/40000)⟩, ⟨347, true, (21271/200000)⟩, ⟨389, true, (37521/200000)⟩, ⟨257, true, (131567/1000000)⟩, ⟨356, true, (177667/1000000)⟩, ⟨369, true, (106189/1000000)⟩, ⟨167, true, (39653/250000)⟩, ⟨268, true, (142311/1000000)⟩, ⟨38, true, (129299/1000000)⟩, ⟨246, true, (134681/1000000)⟩, ⟨234, true, (116169/1000000)⟩, ⟨56, true, (9579/62500)⟩, ⟨469, true, (353139/1000000)⟩, ⟨358, true, (8059/25000)⟩, ⟨259, true, (398977/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨14, true, (85957/200000)⟩, ⟨378, true, (3409/25000)⟩, ⟨267, true, (106281/1000000)⟩, ⟨679, true, (167139/1000000)⟩, ⟨279, true, (197783/500000)⟩, ⟨127, true, (385571/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 37, 38, 41, 42, 49, 50, 52, 53, 54, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 8, 74, 23, 28, 65, 60], ⟨569, true, (213301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 65, 36, 2, 29, 66, 61], ⟨579, true, (25093/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 28, 75, 25, 89, 32, 83], ⟨16, true, (64367/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 64, 37, 4, 90, 33, 84], ⟨17, true, (3828/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [51, 3, 77, 79, 82, 31, 20], ⟨368, true, (33253/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [5, 38, 78, 37, 6, 81], ⟨246, true, (67341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 73, 75, 21, 35, 83, 17], ⟨127, true, (192823/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [52, 74, 76, 22, 19, 83, 35], ⟨279, true, (395721/1000000)⟩⟩]
def state59 : List Endpoint := [⟨279, true, (395721/1000000)⟩, ⟨127, true, (192823/500000)⟩, ⟨246, true, (67341/500000)⟩, ⟨368, true, (33253/250000)⟩, ⟨17, true, (3828/15625)⟩, ⟨16, true, (64367/500000)⟩, ⟨579, true, (25093/200000)⟩, ⟨569, true, (213301/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [53, 75, 77, 23, 27, 34, 7], ⟨679, true, (167261/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [52, 68, 40, 78, 31, 61], ⟨78, false, (545437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [53, 69, 41, 79, 46, 85, 31], ⟨267, true, (53141/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [52, 13, 74, 78, 82, 38, 6], ⟨378, true, (136369/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [51, 32, 75, 76, 63, 23, 87], ⟨257, false, (208017/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [53, 4, 74, 76, 37, 49, 25], ⟨237, true, (72803/500000)⟩⟩, ⟨.polynomial 54, [100, 98, 8], ⟨24, true, (160341/500000)⟩⟩, ⟨.polynomial 55, [101, 95, 4], ⟨27, true, (146141/500000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (146141/500000)⟩, ⟨24, true, (160341/500000)⟩, ⟨237, true, (72803/500000)⟩, ⟨257, false, (208017/500000)⟩, ⟨378, true, (136369/1000000)⟩, ⟨267, true, (53141/500000)⟩, ⟨78, false, (545437/1000000)⟩, ⟨679, true, (167261/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 56, [101, 100, 21], ⟨34, true, (71717/200000)⟩⟩, ⟨.polynomial 57, [102, 14, 85], ⟨13, true, (157367/500000)⟩⟩, ⟨.polynomial 58, [103, 98, 22], ⟨37, true, (5023/15625)⟩⟩, ⟨.polynomial 79, [102, 15, 83], ⟨14, true, (26937/62500)⟩⟩, ⟨.polynomial 62, [21, 37, 87], ⟨245, true, (5467/15625)⟩⟩, ⟨.polynomial 64, [96, 94, 20], ⟨259, true, (399301/1000000)⟩⟩, ⟨.polynomial 1, [91, 10, 81], ⟨358, true, (322369/1000000)⟩⟩, ⟨.polynomial 66, [90, 86, 25], ⟨456, true, (299181/1000000)⟩⟩]
def state61 : List Endpoint := [⟨456, true, (299181/1000000)⟩, ⟨358, true, (322369/1000000)⟩, ⟨259, true, (399301/1000000)⟩, ⟨245, true, (5467/15625)⟩, ⟨14, true, (26937/62500)⟩, ⟨37, true, (5023/15625)⟩, ⟨13, true, (157367/500000)⟩, ⟨34, true, (71717/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [87, 85, 15], ⟨469, true, (353261/1000000)⟩⟩, ⟨.polynomial 4, [54, 32, 103, 102, 71], ⟨234, true, (116179/1000000)⟩⟩, ⟨.polynomial 69, [27, 99, 102, 15, 26], ⟨246, true, (134683/1000000)⟩⟩, ⟨.polynomial 12, [9, 87, 108, 97, 80], ⟨139, true, (52993/500000)⟩⟩, ⟨.polynomial 13, [34, 5, 110, 106, 76], ⟨38, true, (64651/500000)⟩⟩, ⟨.polynomial 16, [46, 42, 88, 14, 39, 112, 83], ⟨278, true, (157419/1000000)⟩⟩, ⟨.polynomial 18, [67, 116, 68, 114, 106, 27, 80], ⟨69, true, (61341/500000)⟩⟩, ⟨.polynomial 71, [115, 41, 110, 10, 44, 106, 88], ⟨468, true, (14297/100000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (14297/100000)⟩, ⟨69, true, (61341/500000)⟩, ⟨278, true, (157419/1000000)⟩, ⟨38, true, (64651/500000)⟩, ⟨139, true, (52993/500000)⟩, ⟨246, true, (134683/1000000)⟩, ⟨234, true, (116179/1000000)⟩, ⟨469, true, (353261/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨468, true, (14297/100000)⟩, ⟨69, true, (61341/500000)⟩, ⟨278, true, (157419/1000000)⟩, ⟨38, true, (64651/500000)⟩, ⟨139, true, (52993/500000)⟩, ⟨246, true, (134683/1000000)⟩, ⟨234, true, (116179/1000000)⟩, ⟨469, true, (353261/1000000)⟩, ⟨456, true, (299181/1000000)⟩, ⟨358, true, (322369/1000000)⟩, ⟨259, true, (399301/1000000)⟩, ⟨245, true, (5467/15625)⟩, ⟨14, true, (26937/62500)⟩, ⟨37, true, (5023/15625)⟩, ⟨34, true, (71717/200000)⟩, ⟨27, true, (146141/500000)⟩, ⟨237, true, (72803/500000)⟩, ⟨257, false, (208017/500000)⟩, ⟨378, true, (136369/1000000)⟩, ⟨78, false, (545437/1000000)⟩, ⟨279, true, (395721/1000000)⟩, ⟨127, true, (192823/500000)⟩, ⟨16, true, (64367/500000)⟩, ⟨579, true, (25093/200000)⟩, ⟨569, true, (213301/1000000)⟩, ⟨247, true, (125321/1000000)⟩, ⟨169, true, (2977/31250)⟩, ⟨346, true, (34517/200000)⟩, ⟨146, true, (86153/250000)⟩, ⟨289, true, (24741/62500)⟩, ⟨239, true, (159199/500000)⟩, ⟨156, true, (8189/40000)⟩, ⟨356, true, (177667/1000000)⟩, ⟨56, true, (9579/62500)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 24, 25, 29, 30, 31, 33, 35, 37, 40, 41, 44, 46, 50, 57, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 23, [9, 84, 80, 35, 3, 73, 54], ⟨268, true, (17789/125000)⟩⟩, ⟨.polynomial 26, [29, 68, 62, 69, 63, 33, 45], ⟨167, true, (79323/500000)⟩⟩, ⟨.polynomial 72, [38, 37, 39, 29, 76, 68, 51], ⟨369, true, (6637/62500)⟩⟩, ⟨.polynomial 74, [9, 34, 73, 76, 37, 11, 52], ⟨356, true, (177727/1000000)⟩⟩, ⟨.polynomial 31, [10, 27, 78, 71, 34, 69, 47], ⟨257, true, (131581/1000000)⟩⟩, ⟨.polynomial 75, [81, 28, 34, 72, 35, 62, 22], ⟨389, true, (18771/100000)⟩⟩, ⟨.polynomial 80, [81, 29, 42, 1, 43, 71, 54], ⟨157, true, (62199/500000)⟩⟩, ⟨.polynomial 76, [21, 64, 88, 16, 20, 71, 58], ⟨347, true, (106361/1000000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (106361/1000000)⟩, ⟨157, true, (62199/500000)⟩, ⟨389, true, (18771/100000)⟩, ⟨257, true, (131581/1000000)⟩, ⟨356, true, (177727/1000000)⟩, ⟨369, true, (6637/62500)⟩, ⟨167, true, (79323/500000)⟩, ⟨268, true, (17789/125000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 81, [19, 34, 71, 80, 18, 36, 56], ⟨156, true, (204889/1000000)⟩⟩, ⟨.polynomial 34, [18, 10, 89, 6, 12, 33, 63], ⟨689, true, (16067/100000)⟩⟩, ⟨.polynomial 35, [94, 92, 15], ⟨24, true, (320683/1000000)⟩⟩, ⟨.polynomial 39, [93, 88, 11], ⟨48, true, (32897/100000)⟩⟩, ⟨.polynomial 41, [47, 83, 9], ⟨239, true, (318401/1000000)⟩⟩, ⟨.polynomial 42, [38, 8, 78], ⟨245, true, (174951/500000)⟩⟩, ⟨.polynomial 43, [87, 86, 5], ⟨125, true, (390889/1000000)⟩⟩, ⟨.polynomial 45, [10, 17, 72], ⟨258, true, (191/500)⟩⟩]
def state64 : List Endpoint := [⟨258, true, (191/500)⟩, ⟨125, true, (390889/1000000)⟩, ⟨245, true, (174951/500000)⟩, ⟨239, true, (318401/1000000)⟩, ⟨48, true, (32897/100000)⟩, ⟨24, true, (320683/1000000)⟩, ⟨689, true, (16067/100000)⟩, ⟨156, true, (204889/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 47, [15, 87, 6], ⟨289, true, (197991/500000)⟩⟩, ⟨.polynomial 77, [9, 84, 82], ⟨345, true, (292361/1000000)⟩⟩, ⟨.polynomial 49, [80, 79, 16], ⟨146, true, (172323/500000)⟩⟩, ⟨.polynomial 51, [7, 75], ⟨248, true, (26771/250000)⟩⟩, ⟨.polynomial 52, [35, 39], ⟨28, true, (34111/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [76, 94, 54, 105, 35, 27, 3], ⟨346, true, (172597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [77, 95, 55, 106, 35, 38, 89], ⟨367, true, (67739/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 19, 56, 106, 102, 27, 81], ⟨169, true, (9527/100000)⟩⟩]
def state65 : List Endpoint := [⟨169, true, (9527/100000)⟩, ⟨367, true, (67739/500000)⟩, ⟨346, true, (172597/1000000)⟩, ⟨28, true, (34111/250000)⟩, ⟨248, true, (26771/250000)⟩, ⟨146, true, (172323/500000)⟩, ⟨345, true, (292361/1000000)⟩, ⟨289, true, (197991/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [77, 90, 46, 107, 65, 91, 17], ⟨567, true, (11319/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 6, 97, 30, 35, 88, 83], ⟨569, true, (667/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 88, 47, 51, 36, 89, 84], ⟨579, true, (125499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 34, 98, 32, 112, 39, 106], ⟨16, true, (64431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 87, 48, 53, 113, 40, 107], ⟨17, true, (245597/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [75, 3, 100, 102, 105, 38, 23], ⟨368, true, (66513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [74, 95, 97, 22, 17, 104, 40], ⟨279, true, (79157/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [75, 96, 98, 23, 28, 38, 5], ⟨679, true, (16731/100000)⟩⟩]
def state66 : List Endpoint := [⟨679, true, (16731/100000)⟩, ⟨279, true, (79157/200000)⟩, ⟨368, true, (66513/500000)⟩, ⟨17, true, (245597/1000000)⟩, ⟨16, true, (64431/500000)⟩, ⟨579, true, (125499/1000000)⟩, ⟨569, true, (667/3125)⟩, ⟨567, true, (11319/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨679, true, (16731/100000)⟩, ⟨279, true, (79157/200000)⟩, ⟨368, true, (66513/500000)⟩, ⟨17, true, (245597/1000000)⟩, ⟨16, true, (64431/500000)⟩, ⟨579, true, (125499/1000000)⟩, ⟨569, true, (667/3125)⟩, ⟨567, true, (11319/100000)⟩, ⟨169, true, (9527/100000)⟩, ⟨367, true, (67739/500000)⟩, ⟨346, true, (172597/1000000)⟩, ⟨28, true, (34111/250000)⟩, ⟨248, true, (26771/250000)⟩, ⟨146, true, (172323/500000)⟩, ⟨289, true, (197991/500000)⟩, ⟨258, true, (191/500)⟩, ⟨125, true, (390889/1000000)⟩, ⟨245, true, (174951/500000)⟩, ⟨239, true, (318401/1000000)⟩, ⟨48, true, (32897/100000)⟩, ⟨24, true, (320683/1000000)⟩, ⟨156, true, (204889/1000000)⟩, ⟨257, true, (131581/1000000)⟩, ⟨356, true, (177727/1000000)⟩, ⟨167, true, (79323/500000)⟩, ⟨38, true, (64651/500000)⟩, ⟨246, true, (134683/1000000)⟩, ⟨234, true, (116179/1000000)⟩, ⟨358, true, (322369/1000000)⟩, ⟨378, true, (136369/1000000)⟩, ⟨247, true, (125321/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨358, false, (5816450271287/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28, 30, 35, 37, 38, 41, 50, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [39, 53, 29, 63, 25, 48], ⟨78, false, (136359/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [38, 8, 58, 62, 66, 29, 3], ⟨378, true, (136373/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [37, 26, 59, 60, 49, 18, 71], ⟨257, false, (41601/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [39, 3, 58, 60, 30, 35, 21], ⟨237, true, (145613/1000000)⟩⟩, ⟨.polynomial 56, [83, 82, 14], ⟨34, true, (358597/1000000)⟩⟩, ⟨.polynomial 58, [84, 79, 14], ⟨37, true, (160739/500000)⟩⟩, ⟨.polynomial 79, [83, 9, 64], ⟨14, true, (431597/1000000)⟩⟩, ⟨.polynomial 64, [76, 74, 13], ⟨259, true, (4993/12500)⟩⟩]
def state67 : List Endpoint := [⟨259, true, (4993/12500)⟩, ⟨14, true, (431597/1000000)⟩, ⟨37, true, (160739/500000)⟩, ⟨34, true, (358597/1000000)⟩, ⟨237, true, (145613/1000000)⟩, ⟨257, false, (41601/100000)⟩, ⟨378, true, (136373/1000000)⟩, ⟨78, false, (136359/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 1, [71, 6, 61], ⟨358, true, (322373/1000000)⟩⟩, ⟨.polynomial 66, [70, 66, 16], ⟨456, true, (29919/100000)⟩⟩, ⟨.polynomial 67, [67, 65, 10], ⟨469, true, (35331/100000)⟩⟩, ⟨.polynomial 68, [49, 84, 87, 85, 10], ⟨56, true, (30653/200000)⟩⟩, ⟨.polynomial 4, [43, 24, 84, 83, 54], ⟨234, true, (14523/125000)⟩⟩, ⟨.polynomial 13, [24, 4, 89, 85, 57], ⟨38, true, (129303/1000000)⟩⟩, ⟨.polynomial 16, [36, 33, 67, 34, 29, 91, 63], ⟨278, true, (157443/1000000)⟩⟩, ⟨.polynomial 71, [93, 30, 88, 32, 34, 84, 67], ⟨468, true, (142987/1000000)⟩⟩]
def state68 : List Endpoint := [⟨468, true, (142987/1000000)⟩, ⟨278, true, (157443/1000000)⟩, ⟨38, true, (129303/1000000)⟩, ⟨234, true, (14523/125000)⟩, ⟨56, true, (30653/200000)⟩, ⟨469, true, (35331/100000)⟩, ⟨456, true, (29919/100000)⟩, ⟨358, true, (322373/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 26, [29, 79, 73, 80, 74, 39, 57], ⟨167, true, (79331/500000)⟩⟩, ⟨.polynomial 72, [50, 49, 51, 27, 87, 79, 63], ⟨369, true, (106193/1000000)⟩⟩, ⟨.polynomial 74, [5, 39, 84, 87, 49, 8, 64], ⟨356, true, (177753/1000000)⟩⟩, ⟨.polynomial 31, [6, 24, 89, 82, 37, 80, 59], ⟨257, true, (65793/500000)⟩⟩, ⟨.polynomial 75, [92, 25, 34, 83, 38, 73, 17], ⟨389, true, (187757/1000000)⟩⟩, ⟨.polynomial 80, [92, 26, 54, 1, 55, 82, 66], ⟨157, true, (62213/500000)⟩⟩, ⟨.polynomial 76, [17, 75, 99, 13, 16, 82, 70], ⟨347, true, (26591/250000)⟩⟩, ⟨.polynomial 81, [40, 31, 82, 91, 15, 36, 68], ⟨156, true, (204963/1000000)⟩⟩]
def state69 : List Endpoint := [⟨156, true, (204963/1000000)⟩, ⟨347, true, (26591/250000)⟩, ⟨157, true, (62213/500000)⟩, ⟨389, true, (187757/1000000)⟩, ⟨257, true, (65793/500000)⟩, ⟨356, true, (177753/1000000)⟩, ⟨369, true, (106193/1000000)⟩, ⟨167, true, (79331/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨156, true, (204963/1000000)⟩, ⟨347, true, (26591/250000)⟩, ⟨157, true, (62213/500000)⟩, ⟨389, true, (187757/1000000)⟩, ⟨257, true, (65793/500000)⟩, ⟨356, true, (177753/1000000)⟩, ⟨369, true, (106193/1000000)⟩, ⟨167, true, (79331/500000)⟩, ⟨468, true, (142987/1000000)⟩, ⟨278, true, (157443/1000000)⟩, ⟨38, true, (129303/1000000)⟩, ⟨234, true, (14523/125000)⟩, ⟨56, true, (30653/200000)⟩, ⟨469, true, (35331/100000)⟩, ⟨358, true, (322373/1000000)⟩, ⟨259, true, (4993/12500)⟩, ⟨14, true, (431597/1000000)⟩, ⟨37, true, (160739/500000)⟩, ⟨34, true, (358597/1000000)⟩, ⟨237, true, (145613/1000000)⟩, ⟨279, true, (79157/200000)⟩, ⟨16, true, (64431/500000)⟩, ⟨246, true, (134683/1000000)⟩, ⟨247, true, (125321/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨456, false, (288817/500000)⟩, ⟨57, true, (102443/500000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 28, 50, 54, 55, 56, 57, 58, 61, 62, 65, 67, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 39, [62, 57, 8], ⟨48, true, (328987/1000000)⟩⟩, ⟨.polynomial 42, [24, 5, 47], ⟨245, true, (349907/1000000)⟩⟩, ⟨.polynomial 45, [6, 11, 40], ⟨258, true, (382029/1000000)⟩⟩, ⟨.polynomial 77, [4, 51, 49], ⟨345, true, (73091/250000)⟩⟩, ⟨.polynomial 49, [47, 46, 11], ⟨146, true, (172331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [42, 58, 17, 69, 23, 16, 1], ⟨346, true, (172603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [43, 59, 18, 70, 23, 25, 54], ⟨367, true, (135481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [42, 54, 28, 70, 36, 55, 9], ⟨567, true, (56597/500000)⟩⟩]
def state70 : List Endpoint := [⟨567, true, (56597/500000)⟩, ⟨367, true, (135481/1000000)⟩, ⟨346, true, (172603/1000000)⟩, ⟨146, true, (172331/500000)⟩, ⟨345, true, (73091/250000)⟩, ⟨258, true, (382029/1000000)⟩, ⟨245, true, (349907/1000000)⟩, ⟨48, true, (328987/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 3, 60, 30, 23, 52, 47], ⟨569, true, (427/2000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [41, 22, 60, 31, 74, 25, 68], ⟨16, true, (64463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 50, 30, 33, 75, 26, 69], ⟨17, true, (49179/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [42, 2, 62, 64, 67, 25, 14], ⟨368, true, (16629/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [42, 58, 60, 13, 18, 25, 3], ⟨679, true, (167331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [41, 5, 55, 59, 63, 27, 1], ⟨378, true, (68187/500000)⟩⟩, ⟨.polynomial 56, [77, 76, 8], ⟨34, true, (358603/1000000)⟩⟩, ⟨.polynomial 57, [78, 5, 62], ⟨13, true, (157463/500000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (157463/500000)⟩, ⟨34, true, (358603/1000000)⟩, ⟨378, true, (68187/500000)⟩, ⟨679, true, (167331/1000000)⟩, ⟨368, true, (16629/125000)⟩, ⟨17, true, (49179/200000)⟩, ⟨16, true, (64463/500000)⟩, ⟨569, true, (427/2000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 58, [79, 74, 9], ⟨37, true, (321481/1000000)⟩⟩, ⟨.polynomial 79, [78, 6, 60], ⟨14, true, (86379/200000)⟩⟩, ⟨.polynomial 64, [71, 69, 9], ⟨259, true, (799/2000)⟩⟩, ⟨.polynomial 1, [67, 5, 57], ⟨358, true, (161187/500000)⟩⟩, ⟨.polynomial 67, [62, 60, 7], ⟨469, true, (353331/1000000)⟩⟩, ⟨.polynomial 71, [83, 18, 78, 19, 20, 74, 58], ⟨468, true, (142993/1000000)⟩⟩, ⟨.polynomial 26, [17, 70, 64, 71, 65, 27, 52], ⟨167, true, (158669/1000000)⟩⟩, ⟨.polynomial 72, [49, 48, 50, 17, 77, 70, 56], ⟨369, true, (53097/500000)⟩⟩]
def state72 : List Endpoint := [⟨369, true, (53097/500000)⟩, ⟨167, true, (158669/1000000)⟩, ⟨468, true, (142993/1000000)⟩, ⟨469, true, (353331/1000000)⟩, ⟨358, true, (161187/500000)⟩, ⟨259, true, (799/2000)⟩, ⟨14, true, (86379/200000)⟩, ⟨37, true, (321481/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨369, true, (53097/500000)⟩, ⟨167, true, (158669/1000000)⟩, ⟨468, true, (142993/1000000)⟩, ⟨469, true, (353331/1000000)⟩, ⟨358, true, (161187/500000)⟩, ⟨259, true, (799/2000)⟩, ⟨14, true, (86379/200000)⟩, ⟨37, true, (321481/1000000)⟩, ⟨13, true, (157463/500000)⟩, ⟨34, true, (358603/1000000)⟩, ⟨16, true, (64463/500000)⟩, ⟨156, true, (204963/1000000)⟩, ⟨38, true, (129303/1000000)⟩, ⟨246, true, (134683/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 24, 34, 46, 48, 49, 54, 56, 57, 58, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 89, 90] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 76, [9, 21, 39, 4, 7, 27, 19], ⟨347, true, (21273/200000)⟩⟩, ⟨.polynomial 32, [5, 11, 39, 30, 13, 12, 21], ⟨168, true, (37823/250000)⟩⟩, ⟨.polynomial 39, [42, 38, 4], ⟨48, true, (328993/1000000)⟩⟩, ⟨.polynomial 82, [13, 39, 1], ⟨18, true, (186609/500000)⟩⟩, ⟨.polynomial 41, [19, 35, 4], ⟨239, true, (318403/1000000)⟩⟩, ⟨.polynomial 77, [4, 35, 33], ⟨345, true, (58473/200000)⟩⟩, ⟨.polynomial 49, [31, 30, 7], ⟨146, true, (344669/1000000)⟩⟩, ⟨.polynomial 83, [1], ⟨135, false, (141527/200000)⟩⟩]
def state73 : List Endpoint := [⟨135, false, (141527/200000)⟩, ⟨146, true, (344669/1000000)⟩, ⟨345, true, (58473/200000)⟩, ⟨239, true, (318403/1000000)⟩, ⟨18, true, (186609/500000)⟩, ⟨48, true, (328993/1000000)⟩, ⟨168, true, (37823/250000)⟩, ⟨347, true, (21273/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [26, 1, 40, 21, 13, 34, 30], ⟨569, true, (106763/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [26, 12, 40, 22, 50, 15, 46], ⟨16, true, (64479/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [26, 38, 40, 9, 10, 13, 1], ⟨679, true, (8367/50000)⟩⟩]
def state74 : List Endpoint := [⟨679, true, (8367/50000)⟩, ⟨16, true, (64479/500000)⟩, ⟨569, true, (106763/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-157463/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-328993/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-186609/500000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-86379/200000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-799/2000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-161187/500000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((141527/200000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-64479/500000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-8367/50000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-344669/1000000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[6]), (-1,[1])]
def factor37 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-318403/1000000),[])]
def factor38 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (157463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((157463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (328993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((328993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (186609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((186609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (86379/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((86379/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (799/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((799/2000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (161187/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((161187/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (141527/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((141527/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (64479/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((64479/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (8367/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((8367/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (344669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((344669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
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
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨123, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨239, true, (318403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((318403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((136917/1000000),(433427/1000000)), ((128069/1000000),(462353/1000000)), ((8446/15625),(806621/1000000)), ((463671/1000000),(806621/1000000)), ((263439/500000),(806621/1000000)), ((58989/100000),(863083/1000000)), ((110189/500000),(49553/100000)), ((228221/1000000),(509143/1000000)), ((622937/1000000),(826883/1000000)), ((231343/500000),(185249/250000)), ((427809/500000),1), ((136917/1000000),(461119/1000000)), ((128069/1000000),(103891/250000)), ((782993/1000000),1)]

def box0 : Box := [((31/251),(2223/5000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((212521/500000),(220/251)), ((23343/55000),(220/251)), ((2777/5000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((361361/500000),1), ((31/251),(273751/500000)), ((31/251),(276431/500000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(517193/1000000)⟩, ⟨1,3,true,(212521/500000)⟩, ⟨1,11,false,(273751/500000)⟩, ⟨2,10,true,(361361/500000)⟩, ⟨3,0,false,(503277/1000000)⟩, ⟨4,0,false,(2223/5000)⟩, ⟨4,5,true,(2777/5000)⟩, ⟨5,12,false,(276431/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(2223/5000)), ((31/251),(528279/1000000)), ((529671/1000000),(433601/500000)), ((212521/500000),(220/251)), ((260473/500000),(53131/62500)), ((2777/5000),(174401/200000)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((211817/250000),1), ((31/251),(273751/500000)), ((31/251),(95399/200000)), ((729393/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(719109/1000000)⟩, ⟨6,4,true,(260473/500000)⟩, ⟨6,12,false,(95399/200000)⟩, ⟨7,2,false,(433601/500000)⟩, ⟨7,10,true,(211817/250000)⟩, ⟨8,4,false,(53131/62500)⟩, ⟨9,5,false,(174401/200000)⟩, ⟨9,13,true,(729393/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(2223/5000)), ((31/251),(528279/1000000)), ((529671/1000000),(433601/500000)), ((212521/500000),(174401/200000)), ((260473/500000),(53131/62500)), ((2777/5000),(174401/200000)), ((43301/200000),(545239/1000000)), ((43301/200000),(66223/125000)), ((615839/1000000),(220/251)), ((419561/1000000),(39147/50000)), ((211817/250000),1), ((31/251),(273751/500000)), ((31/251),(95399/200000)), ((729393/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,true,(2692/15625)⟩, ⟨11,6,false,(545239/1000000)⟩, ⟨12,8,true,(350567/1000000)⟩, ⟨13,9,false,(39147/50000)⟩, ⟨14,6,true,(43301/200000)⟩, ⟨15,8,true,(615839/1000000)⟩, ⟨16,7,false,(66223/125000)⟩, ⟨17,3,false,(174401/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125219/1000000),(2223/5000)), ((24901/200000),(528279/1000000)), ((13319/25000),(433601/500000)), ((212521/500000),(53131/62500)), ((260473/500000),(53131/62500)), ((2777/5000),(174401/200000)), ((43301/200000),(545239/1000000)), ((43301/200000),(66223/125000)), ((615839/1000000),(220/251)), ((108573/250000),(39147/50000)), ((211817/250000),1), ((125051/1000000),(273751/500000)), ((24901/200000),(95399/200000)), ((729393/1000000),1)]
def cutGroup3 : List Cut := [⟨18,0,true,(125051/1000000)⟩, ⟨19,11,true,(125051/1000000)⟩, ⟨20,12,true,(24901/200000)⟩, ⟨21,1,true,(24901/200000)⟩, ⟨22,3,false,(53131/62500)⟩, ⟨23,2,true,(13319/25000)⟩, ⟨24,9,true,(108573/250000)⟩, ⟨25,0,true,(125219/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125219/1000000),(44011/100000)), ((124533/1000000),(528279/1000000)), ((13319/25000),(433601/500000)), ((113511/250000),(53131/62500)), ((260473/500000),(53131/62500)), ((278557/500000),(174401/200000)), ((43301/200000),(545239/1000000)), ((43301/200000),(66223/125000)), ((615839/1000000),(220/251)), ((108573/250000),(39147/50000)), ((211817/250000),1), ((15653/125000),(118061/250000)), ((124533/1000000),(95399/200000)), ((729393/1000000),1)]
def cutGroup4 : List Cut := [⟨26,1,true,(124533/1000000)⟩, ⟨1,3,true,(113511/250000)⟩, ⟨1,11,false,(521103/1000000)⟩, ⟨2,11,false,(118061/250000)⟩, ⟨4,0,false,(44011/100000)⟩, ⟨4,5,true,(278557/500000)⟩, ⟨27,12,true,(124533/1000000)⟩, ⟨28,11,true,(15653/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125219/1000000),(44011/100000)), ((124533/1000000),(258597/500000)), ((13319/25000),(101883/125000)), ((113511/250000),(53131/62500)), ((524033/1000000),(169331/200000)), ((278557/500000),(871213/1000000)), ((43301/200000),(545239/1000000)), ((43301/200000),(66223/125000)), ((615839/1000000),(220/251)), ((108573/250000),(39147/50000)), ((212753/250000),1), ((15653/125000),(118061/250000)), ((124533/1000000),(112649/250000)), ((93257/125000),1)]
def cutGroup5 : List Cut := [⟨29,1,false,(258597/500000)⟩, ⟨5,13,true,(93257/125000)⟩, ⟨6,4,true,(524033/1000000)⟩, ⟨6,12,false,(112649/250000)⟩, ⟨7,2,false,(101883/125000)⟩, ⟨7,10,true,(212753/250000)⟩, ⟨8,4,false,(169331/200000)⟩, ⟨9,5,false,(871213/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125219/1000000),(44011/100000)), ((124533/1000000),(258597/500000)), ((13319/25000),(101883/125000)), ((113511/250000),(53131/62500)), ((524033/1000000),(169331/200000)), ((278557/500000),(871213/1000000)), ((217533/1000000),(101153/200000)), ((10911/50000),(131423/250000)), ((309541/500000),(435851/500000)), ((456273/1000000),(765209/1000000)), ((212753/250000),1), ((15653/125000),(118061/250000)), ((124533/1000000),(112649/250000)), ((93257/125000),1)]
def cutGroup6 : List Cut := [⟨11,6,false,(101153/200000)⟩, ⟨11,7,false,(131423/250000)⟩, ⟨30,8,false,(435851/500000)⟩, ⟨31,9,true,(456273/1000000)⟩, ⟨13,9,false,(765209/1000000)⟩, ⟨32,7,true,(10911/50000)⟩, ⟨14,6,true,(217533/1000000)⟩, ⟨15,8,true,(309541/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67339/500000),(44011/100000)), ((31821/250000),(258597/500000)), ((13319/25000),(101883/125000)), ((113511/250000),(53131/62500)), ((524033/1000000),(101883/125000)), ((278557/500000),(432661/500000)), ((217533/1000000),(101153/200000)), ((10911/50000),(521951/1000000)), ((309541/500000),(419093/500000)), ((456273/1000000),(765209/1000000)), ((212753/250000),1), ((67339/500000),(118061/250000)), ((31821/250000),(112649/250000)), ((93257/125000),1)]
def cutGroup7 : List Cut := [⟨33,8,false,(419093/500000)⟩, ⟨16,7,false,(521951/1000000)⟩, ⟨34,4,false,(101883/125000)⟩, ⟨18,0,true,(67339/500000)⟩, ⟨19,11,true,(67339/500000)⟩, ⟨35,5,false,(432661/500000)⟩, ⟨20,12,true,(31821/250000)⟩, ⟨21,1,true,(31821/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135217/1000000),(44011/100000)), ((63689/500000),(101153/200000)), ((134673/250000),(101883/125000)), ((463671/1000000),(101883/125000)), ((524033/1000000),(101883/125000)), ((142977/250000),(432661/500000)), ((217533/1000000),(101153/200000)), ((10911/50000),(521951/1000000)), ((309541/500000),(419093/500000)), ((456273/1000000),(765209/1000000)), ((212753/250000),1), ((67339/500000),(461119/1000000)), ((31821/250000),(112649/250000)), ((93257/125000),1)]
def cutGroup8 : List Cut := [⟨36,1,false,(101153/200000)⟩, ⟨22,3,false,(101883/125000)⟩, ⟨23,2,true,(134673/250000)⟩, ⟨23,5,true,(142977/250000)⟩, ⟨25,0,true,(135217/1000000)⟩, ⟨26,1,true,(63689/500000)⟩, ⟨1,3,true,(463671/1000000)⟩, ⟨2,11,false,(461119/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((135217/1000000),(433427/1000000)), ((63689/500000),(462353/1000000)), ((134673/250000),(101883/125000)), ((463671/1000000),(101883/125000)), ((263439/500000),(101883/125000)), ((58989/100000),(432661/500000)), ((217533/1000000),(101153/200000)), ((10911/50000),(521951/1000000)), ((309541/500000),(419093/500000)), ((456273/1000000),(765209/1000000)), ((212753/250000),1), ((33809/250000),(461119/1000000)), ((63689/500000),(112649/250000)), ((782993/1000000),1)]
def cutGroup9 : List Cut := [⟨4,0,false,(433427/1000000)⟩, ⟨27,12,true,(63689/500000)⟩, ⟨28,11,true,(33809/250000)⟩, ⟨37,1,false,(496661/1000000)⟩, ⟨29,1,false,(462353/1000000)⟩, ⟨5,13,true,(782993/1000000)⟩, ⟨38,5,true,(58989/100000)⟩, ⟨6,4,true,(263439/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((135217/1000000),(433427/1000000)), ((63689/500000),(462353/1000000)), ((134673/250000),(806621/1000000)), ((463671/1000000),(101883/125000)), ((263439/500000),(101883/125000)), ((58989/100000),(216191/250000)), ((217533/1000000),(49553/100000)), ((10911/50000),(103251/200000)), ((309541/500000),(419093/500000)), ((231343/500000),(185249/250000)), ((427809/500000),1), ((33809/250000),(461119/1000000)), ((63689/500000),(103891/250000)), ((782993/1000000),1)]
def cutGroup10 : List Cut := [⟨6,12,false,(103891/250000)⟩, ⟨7,2,false,(806621/1000000)⟩, ⟨7,10,true,(427809/500000)⟩, ⟨9,5,false,(216191/250000)⟩, ⟨11,6,false,(49553/100000)⟩, ⟨11,7,false,(103251/200000)⟩, ⟨31,9,true,(231343/500000)⟩, ⟨13,9,false,(185249/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((136917/1000000),(433427/1000000)), ((63689/500000),(462353/1000000)), ((134673/250000),(806621/1000000)), ((463671/1000000),(101883/125000)), ((263439/500000),(806621/1000000)), ((58989/100000),(216191/250000)), ((110189/500000),(49553/100000)), ((228221/1000000),(509143/1000000)), ((622937/1000000),(826883/1000000)), ((231343/500000),(185249/250000)), ((427809/500000),1), ((136917/1000000),(461119/1000000)), ((63689/500000),(103891/250000)), ((782993/1000000),1)]
def cutGroup11 : List Cut := [⟨32,7,true,(228221/1000000)⟩, ⟨14,6,true,(110189/500000)⟩, ⟨15,8,true,(622937/1000000)⟩, ⟨33,8,false,(826883/1000000)⟩, ⟨16,7,false,(509143/1000000)⟩, ⟨34,4,false,(806621/1000000)⟩, ⟨18,0,true,(136917/1000000)⟩, ⟨19,11,true,(136917/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨35,5,false,(863083/1000000)⟩, ⟨20,12,true,(128069/1000000)⟩, ⟨21,1,true,(128069/1000000)⟩, ⟨22,3,false,(806621/1000000)⟩, ⟨23,2,true,(8446/15625)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-52276628713/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((96115537/7812500000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1068241513/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-44971495713/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-154325577959/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((340128853/100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-173331259/12500000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-73692381583/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-19028025881/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((1373700449/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1820169893/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-30359980727/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-22282146471/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((19084219693/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (2,5,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨457, false, (235639280947/1000000000000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨138, false, (10090683931/15625000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨134, false, (13008793823/15625000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨245, false, (687014832161/1000000000000)⟩, ⟨123, false, (73205836977/125000000000)⟩, ⟨235, false, (84819/125000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨48, false, (83713/125000)⟩, ⟨14, false, (363083/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (60648503239/100000000000)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨27, false, (250299433949/500000000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (36332244101/100000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (97466591831/1000000000000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (58574324853/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨34, true, (4899092409/15625000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,7) true (235639280947/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((235639280947/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (264765231269/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((264765231269/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (10090683931/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((10090683931/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (232878826127/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((232878826127/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (31686679879/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((31686679879/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (13008793823/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((13008793823/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (235239641293/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((235239641293/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (202900968121/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((202900968121/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (84819/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((84819/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (817327268147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((817327268147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (189871214561/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((189871214561/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (871931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((871931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (427925984061/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((427925984061/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (687014832161/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((687014832161/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (73205836977/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((73205836977/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (84819/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((84819/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (363083/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((363083/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (863083/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((863083/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (292870372543/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((292870372543/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (83713/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((83713/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (363083/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((363083/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,7) true (60648503239/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((60648503239/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (292870372543/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((292870372543/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (806621/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((806621/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (250299433949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((250299433949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (152892011609/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((152892011609/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (302987182741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((302987182741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (164467319049/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-164467319049/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (41666396409/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-41666396409/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (264374553861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-264374553861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (488079104001/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-488079104001/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (36332244101/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-36332244101/100000000000))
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
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (97466591831/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-97466591831/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (58574324853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-58574324853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267310393309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267310393309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4899092409/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4899092409/15625000000))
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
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
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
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
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [[(-1,[125, 67]), (1,[156, 27]), (-1,[126, 57]), (-1,[256, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 7 8
def clause : Clause := [[(-1,[247, 358]), (-1,[478, 235]), (1,[278, 345]), (-1,[248, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(-1,[467, 358]), (1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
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
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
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
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 2 3 8 9
def clause : Clause := [[(-1,[238, 579]), (1,[389, 257]), (-1,[289, 357]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,6,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    signed_clause hs C81.terms (by
      have h := p.upper_area.2
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 67, 37], ⟨14, true, (141733/500000)⟩⟩, ⟨.polynomial 1, [4, 46, 30], ⟨378, false, (139879/500000)⟩⟩, ⟨.polynomial 2, [85, 71, 83, 75, 26], ⟨28, true, (24107/200000)⟩⟩, ⟨.polynomial 3, [65, 60, 63, 61, 10], ⟨234, true, (55747/500000)⟩⟩, ⟨.polynomial 4, [63, 53, 60, 58, 12], ⟨246, true, (33339/250000)⟩⟩, ⟨.polynomial 5, [67, 49, 65, 51, 7], ⟨235, true, (49169/250000)⟩⟩, ⟨.polynomial 5, [68, 50, 66, 52, 21], ⟨138, true, (11699/62500)⟩⟩, ⟨.polynomial 6, [89, 44, 78, 65, 27], ⟨247, true, (31153/250000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (31153/250000)⟩, ⟨138, true, (11699/62500)⟩, ⟨235, true, (49169/250000)⟩, ⟨246, true, (33339/250000)⟩, ⟨234, true, (55747/500000)⟩, ⟨28, true, (24107/200000)⟩, ⟨378, false, (139879/500000)⟩, ⟨14, true, (141733/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [85, 45, 79, 56, 28], ⟨347, true, (102663/1000000)⟩⟩, ⟨.polynomial 8, [5, 41, 65, 56, 13], ⟨248, true, (23641/250000)⟩⟩, ⟨.polynomial 9, [86, 39, 79, 55, 13], ⟨57, true, (61331/250000)⟩⟩, ⟨.polynomial 10, [57, 40, 56, 42, 14], ⟨157, true, (171257/1000000)⟩⟩, ⟨.polynomial 11, [92, 48, 78, 70, 32], ⟨129, true, (100791/1000000)⟩⟩, ⟨.polynomial 12, [88, 43, 79, 59, 31], ⟨139, true, (128249/1000000)⟩⟩, ⟨.polynomial 13, [85, 2, 3, 51, 14], ⟨17, true, (41103/250000)⟩⟩, ⟨.polynomial 14, [12, 59, 84, 75, 24], ⟨38, true, (7507/62500)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (7507/62500)⟩, ⟨17, true, (41103/250000)⟩, ⟨139, true, (128249/1000000)⟩, ⟨129, true, (100791/1000000)⟩, ⟨157, true, (171257/1000000)⟩, ⟨57, true, (61331/250000)⟩, ⟨248, true, (23641/250000)⟩, ⟨347, true, (102663/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [72, 46, 3, 55, 24], ⟨149, true, (108931/1000000)⟩⟩, ⟨.polynomial 16, [62, 87, 46, 94, 61, 88, 38], ⟨378, true, (29367/250000)⟩⟩, ⟨.polynomial 17, [63, 82, 47, 92, 62, 83, 16], ⟨56, true, (7729/50000)⟩⟩, ⟨.polynomial 18, [74, 84, 70, 8, 73, 4, 44], ⟨156, true, (2244/15625)⟩⟩, ⟨.polynomial 19, [68, 84, 58, 4, 63, 90, 36], ⟨346, true, (144387/1000000)⟩⟩, ⟨.polynomial 20, [67, 85, 1, 5, 64, 90, 37], ⟨356, true, (2818/15625)⟩⟩, ⟨.polynomial 21, [11, 82, 51, 105, 85, 16, 39], ⟨237, true, (1563/15625)⟩⟩, ⟨.polynomial 22, [66, 79, 51, 19, 9, 18, 35], ⟨369, true, (107511/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (107511/1000000)⟩, ⟨237, true, (1563/15625)⟩, ⟨356, true, (2818/15625)⟩, ⟨346, true, (144387/1000000)⟩, ⟨156, true, (2244/15625)⟩, ⟨56, true, (7729/50000)⟩, ⟨378, true, (29367/250000)⟩, ⟨149, true, (108931/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [96, 77, 88, 83, 94, 78, 50], ⟨468, true, (127281/1000000)⟩⟩, ⟨.polynomial 24, [69, 104, 94, 86, 9, 79, 49], ⟨268, true, (126031/1000000)⟩⟩, ⟨.polynomial 25, [25, 71, 63, 102, 97, 72, 32], ⟨17, true, (26623/100000)⟩⟩, ⟨.polynomial 26, [19, 71, 61, 21, 17, 72, 33], ⟨278, true, (65733/500000)⟩⟩, ⟨.polynomial 27, [66, 73, 63, 74, 65, 6, 34], ⟨167, true, (97659/500000)⟩⟩, ⟨.polynomial 28, [64, 73, 63, 7, 4, 74, 35], ⟨678, true, (2899/25000)⟩⟩, ⟨.polynomial 29, [102, 23, 94, 78, 100, 73, 53], ⟨468, true, (151511/1000000)⟩⟩, ⟨.polynomial 30, [85, 17, 80, 77, 83, 74, 45], ⟨569, true, (29727/200000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (29727/200000)⟩, ⟨468, true, (151511/1000000)⟩, ⟨678, true, (2899/25000)⟩, ⟨167, true, (97659/500000)⟩, ⟨278, true, (65733/500000)⟩, ⟨17, true, (26623/100000)⟩, ⟨268, true, (126031/1000000)⟩, ⟨468, true, (127281/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [28, 20, 90, 77, 94, 73, 37], ⟨257, true, (131621/1000000)⟩⟩, ⟨.polynomial 32, [77, 101, 102, 76, 17, 13, 57], ⟨168, true, (2087/15625)⟩⟩, ⟨.polynomial 33, [30, 5, 82, 84, 96, 69, 46], ⟨367, true, (54399/500000)⟩⟩, ⟨.polynomial 34, [114, 107, 30], ⟨24, true, (79839/250000)⟩⟩, ⟨.polynomial 35, [115, 17, 90], ⟨25, true, (17029/50000)⟩⟩, ⟨.polynomial 36, [111, 109, 16], ⟨34, true, (330387/1000000)⟩⟩, ⟨.polynomial 37, [112, 103, 3], ⟨37, true, (147399/500000)⟩⟩, ⟨.polynomial 38, [110, 28, 80], ⟨45, true, (107831/250000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (107831/250000)⟩, ⟨37, true, (147399/500000)⟩, ⟨34, true, (330387/1000000)⟩, ⟨25, true, (17029/50000)⟩, ⟨24, true, (79839/250000)⟩, ⟨367, true, (54399/500000)⟩, ⟨168, true, (2087/15625)⟩, ⟨257, true, (131621/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (107831/250000)⟩, ⟨37, true, (147399/500000)⟩, ⟨34, true, (330387/1000000)⟩, ⟨25, true, (17029/50000)⟩, ⟨24, true, (79839/250000)⟩, ⟨168, true, (2087/15625)⟩, ⟨257, true, (131621/1000000)⟩, ⟨569, true, (29727/200000)⟩, ⟨468, true, (151511/1000000)⟩, ⟨678, true, (2899/25000)⟩, ⟨167, true, (97659/500000)⟩, ⟨278, true, (65733/500000)⟩, ⟨17, true, (26623/100000)⟩, ⟨268, true, (126031/1000000)⟩, ⟨369, true, (107511/1000000)⟩, ⟨237, true, (1563/15625)⟩, ⟨356, true, (2818/15625)⟩, ⟨56, true, (7729/50000)⟩, ⟨378, true, (29367/250000)⟩, ⟨149, true, (108931/1000000)⟩, ⟨38, true, (7507/62500)⟩, ⟨139, true, (128249/1000000)⟩, ⟨157, true, (171257/1000000)⟩, ⟨57, true, (61331/250000)⟩, ⟨347, true, (102663/1000000)⟩, ⟨247, true, (31153/250000)⟩, ⟨138, true, (11699/62500)⟩, ⟨246, true, (33339/250000)⟩, ⟨234, true, (55747/500000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨245, false, (687014832161/1000000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨48, false, (83713/125000)⟩, ⟨14, false, (363083/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (60648503239/100000000000)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (36332244101/100000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 35, 36, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 73, 74, 75, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 98, 100, 101, 102, 104, 105, 106, 108, 109, 111, 112, 114, 116, 118, 119, 120, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [82, 12, 57], ⟨14, true, (45223/100000)⟩⟩, ⟨.polynomial 40, [84, 78, 9], ⟨48, true, (337511/1000000)⟩⟩, ⟨.polynomial 41, [25, 43, 53], ⟨78, false, (524759/1000000)⟩⟩, ⟨.polynomial 42, [83, 80, 8], ⟨18, true, (19973/62500)⟩⟩, ⟨.polynomial 43, [79, 71, 18], ⟨239, true, (293511/1000000)⟩⟩, ⟨.polynomial 44, [30, 11, 65], ⟨245, true, (349233/1000000)⟩⟩, ⟨.polynomial 45, [76, 73, 13], ⟨259, true, (66927/200000)⟩⟩, ⟨.polynomial 46, [13, 18, 58], ⟨258, true, (356087/1000000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (356087/1000000)⟩, ⟨259, true, (66927/200000)⟩, ⟨245, true, (349233/1000000)⟩, ⟨239, true, (293511/1000000)⟩, ⟨18, true, (19973/62500)⟩, ⟨78, false, (524759/1000000)⟩, ⟨48, true, (337511/1000000)⟩, ⟨14, true, (45223/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [77, 76, 18], ⟨127, true, (190659/500000)⟩⟩, ⟨.polynomial 48, [33, 72, 69], ⟨345, true, (288663/1000000)⟩⟩, ⟨.polynomial 49, [73, 28, 61], ⟨358, true, (75867/250000)⟩⟩, ⟨.polynomial 50, [68, 67, 21], ⟨146, true, (190659/500000)⟩⟩, ⟨.polynomial 51, [10, 62], ⟨248, true, (68793/500000)⟩⟩, ⟨.polynomial 52, [99, 10], ⟨28, true, (135883/1000000)⟩⟩, ⟨.polynomial 53, [17, 48], ⟨29, true, (57337/500000)⟩⟩, ⟨.polynomial 54, [14, 60], ⟨15, true, (73603/500000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (73603/500000)⟩, ⟨29, true, (57337/500000)⟩, ⟨28, true, (135883/1000000)⟩, ⟨248, true, (68793/500000)⟩, ⟨146, true, (190659/500000)⟩, ⟨358, true, (75867/250000)⟩, ⟨345, true, (288663/1000000)⟩, ⟨127, true, (190659/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [65, 86, 33, 103, 17, 31, 79], ⟨367, true, (15683/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 33, 34, 101, 96, 38, 69], ⟨169, true, (19951/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [65, 80, 98, 102, 41, 81, 40], ⟨567, true, (12961/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 81, 99, 103, 100, 8, 72], ⟨568, true, (369517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [66, 3, 98, 104, 4, 84, 42], ⟨156, true, (1047/5000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [65, 78, 33, 103, 25, 94], ⟨247, true, (6489/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [66, 79, 34, 104, 24, 88], ⟨347, true, (5241/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 31, 100, 106, 23, 104], ⟨56, true, (15627/100000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (15627/100000)⟩, ⟨347, true, (5241/50000)⟩, ⟨247, true, (6489/50000)⟩, ⟨156, true, (1047/5000)⟩, ⟨568, true, (369517/1000000)⟩, ⟨567, true, (12961/100000)⟩, ⟨169, true, (19951/200000)⟩, ⟨367, true, (15683/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [67, 32, 101, 107, 23, 20], ⟨16, true, (107177/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [66, 5, 102, 1, 23, 84], ⟨468, true, (154521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 31, 103, 1, 115, 102, 100], ⟨236, true, (5841/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [24, 36, 104, 105, 75, 90, 16], ⟨356, false, (112613/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [67, 88, 34, 6, 102, 93, 17], ⟨378, true, (66379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [67, 17, 98, 56, 101, 48], ⟨469, true, (326179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 18, 99, 57, 23, 88, 82], ⟨569, true, (100329/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 88, 22, 9, 24, 89, 83], ⟨579, true, (14907/125000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (14907/125000)⟩, ⟨569, true, (100329/500000)⟩, ⟨469, true, (326179/1000000)⟩, ⟨378, true, (66379/500000)⟩, ⟨356, false, (112613/250000)⟩, ⟨236, true, (5841/50000)⟩, ⟨468, true, (154521/1000000)⟩, ⟨16, true, (107177/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (14907/125000)⟩, ⟨569, true, (100329/500000)⟩, ⟨469, true, (326179/1000000)⟩, ⟨378, true, (66379/500000)⟩, ⟨356, false, (112613/250000)⟩, ⟨236, true, (5841/50000)⟩, ⟨468, true, (154521/1000000)⟩, ⟨347, true, (5241/50000)⟩, ⟨156, true, (1047/5000)⟩, ⟨568, true, (369517/1000000)⟩, ⟨567, true, (12961/100000)⟩, ⟨169, true, (19951/200000)⟩, ⟨29, true, (57337/500000)⟩, ⟨28, true, (135883/1000000)⟩, ⟨248, true, (68793/500000)⟩, ⟨146, true, (190659/500000)⟩, ⟨358, true, (75867/250000)⟩, ⟨345, true, (288663/1000000)⟩, ⟨258, true, (356087/1000000)⟩, ⟨245, true, (349233/1000000)⟩, ⟨239, true, (293511/1000000)⟩, ⟨14, true, (45223/100000)⟩, ⟨257, true, (131621/1000000)⟩, ⟨167, true, (97659/500000)⟩, ⟨268, true, (126031/1000000)⟩, ⟨369, true, (107511/1000000)⟩, ⟨149, true, (108931/1000000)⟩, ⟨38, true, (7507/62500)⟩, ⟨57, true, (61331/250000)⟩, ⟨138, true, (11699/62500)⟩, ⟨246, true, (33339/250000)⟩, ⟨234, true, (55747/500000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨245, false, (687014832161/1000000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨14, false, (363083/500000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (36332244101/100000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 26, 27, 31, 38, 42, 45, 46, 51, 52, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [40, 2, 68, 30, 84, 21, 77], ⟨16, true, (26263/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [40, 9, 70, 71, 32, 18, 68], ⟨346, true, (179301/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [41, 10, 71, 72, 76, 18, 31], ⟨368, true, (26061/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [40, 4, 71, 73, 22, 75], ⟨246, true, (142981/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [41, 5, 72, 74, 45, 66, 30], ⟨146, false, (14587/25000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [42, 6, 73, 75, 45, 64], ⟨469, false, (310089/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [41, 67, 70, 13, 11, 2, 76], ⟨267, true, (26897/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [42, 68, 71, 14, 32, 9, 8], ⟨679, true, (171487/1000000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (171487/1000000)⟩, ⟨267, true, (26897/250000)⟩, ⟨469, false, (310089/500000)⟩, ⟨146, false, (14587/25000)⟩, ⟨246, true, (142981/1000000)⟩, ⟨368, true, (26061/200000)⟩, ⟨346, true, (179301/1000000)⟩, ⟨16, true, (26263/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [41, 60, 11, 72, 35, 52], ⟨78, false, (494429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [41, 19, 66, 70, 23, 27, 33], ⟨278, true, (169263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [42, 20, 67, 71, 76, 26, 7], ⟨378, true, (27303/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 34, 68, 69, 84, 7], ⟨247, true, (26681/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [7, 35, 69, 70, 54, 83, 82], ⟨257, false, (197639/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [7, 5, 68, 70, 44, 18, 33], ⟨237, true, (139587/1000000)⟩⟩, ⟨.polynomial 55, [97, 90, 7], ⟨27, true, (73397/250000)⟩⟩, ⟨.polynomial 56, [96, 95, 13], ⟨34, true, (365301/1000000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (365301/1000000)⟩, ⟨27, true, (73397/250000)⟩, ⟨237, true, (139587/1000000)⟩, ⟨257, false, (197639/500000)⟩, ⟨247, true, (26681/200000)⟩, ⟨378, true, (27303/200000)⟩, ⟨278, true, (169263/1000000)⟩, ⟨78, false, (494429/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [97, 15, 79], ⟨13, true, (63463/200000)⟩⟩, ⟨.polynomial 58, [97, 92, 23], ⟨48, true, (340521/1000000)⟩⟩, ⟨.polynomial 59, [23, 87, 81], ⟨123, true, (15141/50000)⟩⟩, ⟨.polynomial 60, [24, 87, 44], ⟨239, true, (317331/1000000)⟩⟩, ⟨.polynomial 61, [8, 42, 81], ⟨245, true, (179013/500000)⟩⟩, ⟨.polynomial 62, [91, 89, 22], ⟨259, true, (193329/500000)⟩⟩, ⟨.polynomial 1, [86, 11, 74], ⟨358, true, (64503/200000)⟩⟩, ⟨.polynomial 63, [84, 80, 33], ⟨456, true, (31561/100000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (31561/100000)⟩, ⟨358, true, (64503/200000)⟩, ⟨259, true, (193329/500000)⟩, ⟨245, true, (179013/500000)⟩, ⟨239, true, (317331/1000000)⟩, ⟨123, true, (15141/50000)⟩, ⟨48, true, (340521/1000000)⟩, ⟨13, true, (63463/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [81, 79, 16], ⟨469, true, (357487/1000000)⟩⟩, ⟨.polynomial 65, [53, 100, 103, 101, 16], ⟨56, true, (88341/500000)⟩⟩, ⟨.polynomial 3, [7, 40, 100, 99, 62], ⟨234, true, (130859/1000000)⟩⟩, ⟨.polynomial 4, [6, 95, 99, 97, 64], ⟨246, true, (144187/1000000)⟩⟩, ⟨.polynomial 66, [93, 25, 5, 91, 32], ⟨138, true, (10977/50000)⟩⟩, ⟨.polynomial 7, [13, 87, 108, 96, 75], ⟨347, true, (27323/250000)⟩⟩, ⟨.polynomial 67, [103, 87, 2, 88, 25], ⟨247, true, (133597/1000000)⟩⟩, ⟨.polynomial 11, [115, 57, 108, 104, 77], ⟨129, true, (102831/1000000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (102831/1000000)⟩, ⟨247, true, (133597/1000000)⟩, ⟨347, true, (27323/250000)⟩, ⟨138, true, (10977/50000)⟩, ⟨246, true, (144187/1000000)⟩, ⟨234, true, (130859/1000000)⟩, ⟨56, true, (88341/500000)⟩, ⟨469, true, (357487/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [15, 85, 109, 97, 77], ⟨139, true, (33583/250000)⟩⟩, ⟨.polynomial 14, [46, 10, 111, 107, 71], ⟨38, true, (66293/500000)⟩⟩, ⟨.polynomial 15, [106, 87, 2, 93, 71], ⟨149, true, (10921/100000)⟩⟩, ⟨.polynomial 16, [99, 17, 87, 19, 12, 114, 82], ⟨378, true, (138601/1000000)⟩⟩, ⟨.polynomial 20, [101, 111, 44, 2, 99, 114, 79], ⟨356, true, (19483/100000)⟩⟩, ⟨.polynomial 22, [100, 109, 48, 10, 4, 9, 78], ⟨369, true, (7081/62500)⟩⟩, ⟨.polynomial 24, [15, 121, 116, 43, 4, 108, 87], ⟨268, true, (7649/50000)⟩⟩, ⟨.polynomial 68, [16, 51, 117, 19, 5, 17, 88], ⟨289, true, (382431/1000000)⟩⟩]
def state13 : List Endpoint := [⟨289, true, (382431/1000000)⟩, ⟨268, true, (7649/50000)⟩, ⟨369, true, (7081/62500)⟩, ⟨356, true, (19483/100000)⟩, ⟨378, true, (138601/1000000)⟩, ⟨149, true, (10921/100000)⟩, ⟨38, true, (66293/500000)⟩, ⟨139, true, (33583/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨289, true, (382431/1000000)⟩, ⟨268, true, (7649/50000)⟩, ⟨369, true, (7081/62500)⟩, ⟨356, true, (19483/100000)⟩, ⟨378, true, (138601/1000000)⟩, ⟨149, true, (10921/100000)⟩, ⟨38, true, (66293/500000)⟩, ⟨139, true, (33583/250000)⟩, ⟨129, true, (102831/1000000)⟩, ⟨247, true, (133597/1000000)⟩, ⟨347, true, (27323/250000)⟩, ⟨138, true, (10977/50000)⟩, ⟨246, true, (144187/1000000)⟩, ⟨234, true, (130859/1000000)⟩, ⟨56, true, (88341/500000)⟩, ⟨469, true, (357487/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨358, true, (64503/200000)⟩, ⟨259, true, (193329/500000)⟩, ⟨239, true, (317331/1000000)⟩, ⟨123, true, (15141/50000)⟩, ⟨48, true, (340521/1000000)⟩, ⟨27, true, (73397/250000)⟩, ⟨237, true, (139587/1000000)⟩, ⟨257, false, (197639/500000)⟩, ⟨278, true, (169263/1000000)⟩, ⟨78, false, (494429/1000000)⟩, ⟨267, true, (26897/250000)⟩, ⟨469, false, (310089/500000)⟩, ⟨16, true, (26263/200000)⟩, ⟨579, true, (14907/125000)⟩, ⟨236, true, (5841/50000)⟩, ⟨568, true, (369517/1000000)⟩, ⟨567, true, (12961/100000)⟩, ⟨146, true, (190659/500000)⟩, ⟨14, true, (45223/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨14, false, (363083/500000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 30, 31, 33, 34, 39, 40, 45, 49, 50, 55, 61, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [66, 72, 34, 18, 16, 8, 45], ⟨156, true, (224093/1000000)⟩⟩, ⟨.polynomial 25, [36, 69, 63, 86, 83, 70, 41], ⟨17, true, (299589/1000000)⟩⟩, ⟨.polynomial 27, [36, 70, 63, 71, 64, 5, 42], ⟨167, true, (43681/200000)⟩⟩, ⟨.polynomial 29, [86, 14, 81, 74, 24, 70, 55], ⟨468, true, (10401/62500)⟩⟩, ⟨.polynomial 70, [78, 9, 76, 70, 22, 38, 50], ⟨569, true, (809/4000)⟩⟩, ⟨.polynomial 71, [18, 35, 80, 73, 24, 70, 44], ⟨257, true, (138429/1000000)⟩⟩, ⟨.polynomial 72, [83, 36, 6, 74, 25, 62, 30], ⟨389, true, (24087/125000)⟩⟩, ⟨.polynomial 32, [24, 36, 88, 74, 13, 6, 60], ⟨168, true, (84677/500000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (84677/500000)⟩, ⟨389, true, (24087/125000)⟩, ⟨257, true, (138429/1000000)⟩, ⟨569, true, (809/4000)⟩, ⟨468, true, (10401/62500)⟩, ⟨167, true, (43681/200000)⟩, ⟨17, true, (299589/1000000)⟩, ⟨156, true, (224093/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [21, 5, 79, 35, 28, 69, 54], ⟨367, true, (25531/200000)⟩⟩, ⟨.polynomial 37, [93, 88, 0], ⟨37, true, (62731/200000)⟩⟩, ⟨.polynomial 39, [92, 8, 72], ⟨14, true, (485589/1000000)⟩⟩, ⟨.polynomial 40, [94, 89, 7], ⟨48, true, (11013/31250)⟩⟩, ⟨.polynomial 43, [43, 84, 14], ⟨239, true, (80779/250000)⟩⟩, ⟨.polynomial 44, [22, 7, 78], ⟨245, true, (182513/500000)⟩⟩, ⟨.polynomial 45, [88, 86, 9], ⟨259, true, (1553/4000)⟩⟩, ⟨.polynomial 46, [9, 40, 71], ⟨258, true, (100173/250000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (100173/250000)⟩, ⟨259, true, (1553/4000)⟩, ⟨245, true, (182513/500000)⟩, ⟨239, true, (80779/250000)⟩, ⟨48, true, (11013/31250)⟩, ⟨14, true, (485589/1000000)⟩, ⟨37, true, (62731/200000)⟩, ⟨367, true, (25531/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [89, 43, 13], ⟨127, true, (418993/1000000)⟩⟩, ⟨.polynomial 48, [27, 85, 82], ⟨345, true, (73823/250000)⟩⟩, ⟨.polynomial 49, [86, 22, 74], ⟨358, true, (324601/1000000)⟩⟩, ⟨.polynomial 50, [81, 80, 16], ⟨146, true, (80881/200000)⟩⟩, ⟨.polynomial 51, [8, 75], ⟨248, true, (71831/500000)⟩⟩, ⟨.polynomial 52, [43, 47], ⟨28, true, (151693/1000000)⟩⟩, ⟨.polynomial 73, [54, 60], ⟨356, true, (201281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [77, 97, 37, 109, 13, 46, 91], ⟨367, true, (140013/1000000)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (140013/1000000)⟩, ⟨356, true, (201281/1000000)⟩, ⟨28, true, (151693/1000000)⟩, ⟨248, true, (71831/500000)⟩, ⟨146, true, (80881/200000)⟩, ⟨358, true, (324601/1000000)⟩, ⟨345, true, (73823/250000)⟩, ⟨127, true, (418993/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 1, 38, 108, 104, 31, 81], ⟨169, true, (102053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 92, 54, 109, 106, 6, 83], ⟨568, true, (383939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [74, 0, 104, 40, 14, 90], ⟨468, true, (166791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 19, 105, 56, 115, 47, 104], ⟨236, true, (119871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 8, 101, 40, 13, 91, 85], ⟨569, true, (23251/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 91, 12, 38, 14, 92, 86], ⟨579, true, (62541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 45, 102, 42, 117, 19, 110], ⟨16, true, (134873/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [75, 30, 104, 105, 44, 13, 102], ⟨346, true, (12171/62500)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (12171/62500)⟩, ⟨16, true, (134873/1000000)⟩, ⟨579, true, (62541/500000)⟩, ⟨569, true, (23251/100000)⟩, ⟨236, true, (119871/1000000)⟩, ⟨468, true, (166791/1000000)⟩, ⟨568, true, (383939/1000000)⟩, ⟨169, true, (102053/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (12171/62500)⟩, ⟨16, true, (134873/1000000)⟩, ⟨579, true, (62541/500000)⟩, ⟨569, true, (23251/100000)⟩, ⟨236, true, (119871/1000000)⟩, ⟨468, true, (166791/1000000)⟩, ⟨568, true, (383939/1000000)⟩, ⟨169, true, (102053/1000000)⟩, ⟨367, true, (140013/1000000)⟩, ⟨356, true, (201281/1000000)⟩, ⟨28, true, (151693/1000000)⟩, ⟨248, true, (71831/500000)⟩, ⟨146, true, (80881/200000)⟩, ⟨358, true, (324601/1000000)⟩, ⟨258, true, (100173/250000)⟩, ⟨245, true, (182513/500000)⟩, ⟨239, true, (80779/250000)⟩, ⟨14, true, (485589/1000000)⟩, ⟨389, true, (24087/125000)⟩, ⟨257, true, (138429/1000000)⟩, ⟨167, true, (43681/200000)⟩, ⟨268, true, (7649/50000)⟩, ⟨369, true, (7081/62500)⟩, ⟨378, true, (138601/1000000)⟩, ⟨149, true, (10921/100000)⟩, ⟨38, true, (66293/500000)⟩, ⟨347, true, (27323/250000)⟩, ⟨234, true, (130859/1000000)⟩, ⟨469, true, (357487/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨14, false, (363083/500000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 21, 25, 26, 29, 33, 34, 36, 37, 38, 42, 45, 47, 48, 60, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [38, 3, 68, 70, 15, 71], ⟨246, true, (72573/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [39, 4, 69, 71, 74, 14, 19], ⟨368, true, (69203/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [40, 5, 70, 72, 44, 64, 26], ⟨146, false, (291721/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [39, 64, 67, 29, 25, 31, 6], ⟨679, true, (94629/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [38, 56, 27, 68, 29, 48], ⟨78, false, (245969/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [39, 57, 28, 69, 9, 75, 26], ⟨267, true, (110341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [39, 37, 63, 67, 17, 20, 27], ⟨278, true, (190439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [40, 38, 64, 68, 73, 20, 5], ⟨378, true, (141649/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (141649/1000000)⟩, ⟨278, true, (190439/1000000)⟩, ⟨267, true, (110341/1000000)⟩, ⟨78, false, (245969/500000)⟩, ⟨679, true, (94629/500000)⟩, ⟨146, false, (291721/500000)⟩, ⟨368, true, (69203/500000)⟩, ⟨246, true, (72573/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 28, 65, 66, 80, 7], ⟨247, true, (66879/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [39, 5, 64, 66, 36, 13, 25], ⟨237, true, (76851/500000)⟩⟩, ⟨.polynomial 55, [92, 85, 4], ⟨27, true, (296341/1000000)⟩⟩, ⟨.polynomial 56, [91, 90, 11], ⟨34, true, (5949/15625)⟩⟩, ⟨.polynomial 57, [92, 13, 75], ⟨13, true, (320873/1000000)⟩⟩, ⟨.polynomial 74, [93, 88, 21], ⟨37, true, (326013/1000000)⟩⟩, ⟨.polynomial 58, [93, 88, 19], ⟨48, true, (352791/1000000)⟩⟩, ⟨.polynomial 59, [19, 84, 78], ⟨123, true, (305871/1000000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (305871/1000000)⟩, ⟨48, true, (352791/1000000)⟩, ⟨37, true, (326013/1000000)⟩, ⟨13, true, (320873/1000000)⟩, ⟨34, true, (5949/15625)⟩, ⟨27, true, (296341/1000000)⟩, ⟨237, true, (76851/500000)⟩, ⟨247, true, (66879/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [20, 84, 38], ⟨239, true, (326167/1000000)⟩⟩, ⟨.polynomial 61, [8, 36, 78], ⟨245, true, (365187/1000000)⟩⟩, ⟨.polynomial 75, [37, 11, 70], ⟨258, true, (105467/250000)⟩⟩, ⟨.polynomial 62, [89, 87, 22], ⟨259, true, (41851/100000)⟩⟩, ⟨.polynomial 1, [84, 12, 72], ⟨358, true, (327649/1000000)⟩⟩, ⟨.polynomial 64, [78, 76, 17], ⟨469, true, (187629/500000)⟩⟩, ⟨.polynomial 65, [54, 96, 99, 97, 17], ⟨56, true, (177577/1000000)⟩⟩, ⟨.polynomial 3, [7, 34, 96, 95, 60], ⟨234, true, (66833/500000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (66833/500000)⟩, ⟨56, true, (177577/1000000)⟩, ⟨469, true, (187629/500000)⟩, ⟨358, true, (327649/1000000)⟩, ⟨259, true, (41851/100000)⟩, ⟨258, true, (105467/250000)⟩, ⟨245, true, (365187/1000000)⟩, ⟨239, true, (326167/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [6, 92, 95, 94, 62], ⟨246, true, (9073/62500)⟩⟩, ⟨.polynomial 67, [97, 82, 0, 83, 22], ⟨247, true, (66881/500000)⟩⟩, ⟨.polynomial 11, [109, 50, 102, 98, 72], ⟨129, true, (102867/1000000)⟩⟩, ⟨.polynomial 12, [14, 80, 103, 92, 72], ⟨139, true, (134897/1000000)⟩⟩, ⟨.polynomial 14, [38, 7, 105, 101, 67], ⟨38, true, (139777/1000000)⟩⟩, ⟨.polynomial 15, [100, 82, 2, 88, 67], ⟨149, true, (21843/200000)⟩⟩, ⟨.polynomial 16, [94, 15, 82, 18, 9, 108, 77], ⟨378, true, (35757/250000)⟩⟩, ⟨.polynomial 22, [94, 102, 38, 7, 3, 6, 73], ⟨369, true, (14279/125000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (14279/125000)⟩, ⟨378, true, (35757/250000)⟩, ⟨149, true, (21843/200000)⟩, ⟨38, true, (139777/1000000)⟩, ⟨139, true, (134897/1000000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨247, true, (66881/500000)⟩, ⟨246, true, (9073/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [111, 13, 106, 14, 17, 102, 82], ⟨468, true, (86667/500000)⟩⟩, ⟨.polynomial 24, [12, 115, 110, 37, 4, 103, 82], ⟨268, true, (78513/500000)⟩⟩, ⟨.polynomial 69, [96, 102, 46, 14, 63, 7, 75], ⟨156, true, (249117/1000000)⟩⟩, ⟨.polynomial 25, [52, 99, 93, 116, 113, 100, 71], ⟨17, true, (306183/1000000)⟩⟩, ⟨.polynomial 27, [48, 100, 93, 101, 94, 45, 72], ⟨167, true, (56061/250000)⟩⟩, ⟨.polynomial 28, [94, 16, 93, 46, 4, 101, 73], ⟨678, true, (138817/1000000)⟩⟩, ⟨.polynomial 71, [14, 40, 109, 102, 21, 99, 73], ⟨257, true, (17609/125000)⟩⟩, ⟨.polynomial 76, [27, 91, 117, 18, 25, 99, 83], ⟨347, true, (111459/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (111459/1000000)⟩, ⟨257, true, (17609/125000)⟩, ⟨678, true, (138817/1000000)⟩, ⟨167, true, (56061/250000)⟩, ⟨17, true, (306183/1000000)⟩, ⟨156, true, (249117/1000000)⟩, ⟨268, true, (78513/500000)⟩, ⟨468, true, (86667/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (111459/1000000)⟩, ⟨257, true, (17609/125000)⟩, ⟨678, true, (138817/1000000)⟩, ⟨167, true, (56061/250000)⟩, ⟨17, true, (306183/1000000)⟩, ⟨156, true, (249117/1000000)⟩, ⟨268, true, (78513/500000)⟩, ⟨468, true, (86667/500000)⟩, ⟨369, true, (14279/125000)⟩, ⟨378, true, (35757/250000)⟩, ⟨149, true, (21843/200000)⟩, ⟨38, true, (139777/1000000)⟩, ⟨139, true, (134897/1000000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨247, true, (66881/500000)⟩, ⟨246, true, (9073/62500)⟩, ⟨234, true, (66833/500000)⟩, ⟨56, true, (177577/1000000)⟩, ⟨469, true, (187629/500000)⟩, ⟨358, true, (327649/1000000)⟩, ⟨259, true, (41851/100000)⟩, ⟨123, true, (305871/1000000)⟩, ⟨37, true, (326013/1000000)⟩, ⟨27, true, (296341/1000000)⟩, ⟨237, true, (76851/500000)⟩, ⟨278, true, (190439/1000000)⟩, ⟨267, true, (110341/1000000)⟩, ⟨78, false, (245969/500000)⟩, ⟨16, true, (134873/1000000)⟩, ⟨236, true, (119871/1000000)⟩, ⟨568, true, (383939/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 29, 30, 33, 34, 35, 41, 44, 46, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 32, [19, 28, 77, 64, 11, 5, 50], ⟨168, true, (177969/1000000)⟩⟩, ⟨.polynomial 39, [79, 5, 60], ⟨14, true, (492183/1000000)⟩⟩, ⟨.polynomial 40, [81, 76, 9], ⟨48, true, (179667/500000)⟩⟩, ⟨.polynomial 43, [32, 71, 11], ⟨239, true, (327103/1000000)⟩⟩, ⟨.polynomial 44, [18, 5, 66], ⟨245, true, (183817/500000)⟩⟩, ⟨.polynomial 46, [6, 30, 58], ⟨258, true, (424311/1000000)⟩⟩, ⟨.polynomial 47, [75, 32, 9], ⟨127, true, (85517/200000)⟩⟩, ⟨.polynomial 48, [7, 72, 69], ⟨345, true, (297459/1000000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (297459/1000000)⟩, ⟨127, true, (85517/200000)⟩, ⟨258, true, (424311/1000000)⟩, ⟨245, true, (183817/500000)⟩, ⟨239, true, (327103/1000000)⟩, ⟨48, true, (179667/500000)⟩, ⟨14, true, (492183/1000000)⟩, ⟨168, true, (177969/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [73, 17, 61], ⟨358, true, (82257/250000)⟩⟩, ⟨.polynomial 50, [68, 67, 12], ⟨146, true, (102561/250000)⟩⟩, ⟨.polynomial 51, [7, 62], ⟨248, true, (73241/500000)⟩⟩, ⟨.polynomial 52, [34, 38], ⟨28, true, (153837/1000000)⟩⟩, ⟨.polynomial 73, [42, 48], ⟨356, true, (13071/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [64, 83, 30, 95, 35, 37, 78], ⟨367, true, (146059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 1, 31, 94, 90, 26, 68], ⟨169, true, (102223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [64, 79, 43, 95, 92, 6, 70], ⟨568, true, (193459/500000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (193459/500000)⟩, ⟨169, true, (102223/1000000)⟩, ⟨367, true, (146059/1000000)⟩, ⟨356, true, (13071/62500)⟩, ⟨28, true, (153837/1000000)⟩, ⟨248, true, (73241/500000)⟩, ⟨146, true, (102561/250000)⟩, ⟨358, true, (82257/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 15, 90, 44, 100, 37, 89], ⟨236, true, (60131/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [44, 19, 91, 92, 67, 82, 8], ⟨356, false, (421857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 8, 87, 33, 38, 78, 72], ⟨569, true, (249029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 78, 12, 33, 39, 79, 73], ⟨579, true, (128371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 38, 88, 35, 103, 18, 96], ⟨16, true, (16947/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [63, 26, 90, 91, 37, 13, 88], ⟨346, true, (197121/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [62, 3, 90, 92, 17, 93], ⟨246, true, (145503/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [63, 4, 91, 93, 67, 86, 33], ⟨146, false, (583441/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (583441/1000000)⟩, ⟨246, true, (145503/1000000)⟩, ⟨346, true, (197121/1000000)⟩, ⟨16, true, (16947/125000)⟩, ⟨579, true, (128371/1000000)⟩, ⟨569, true, (249029/1000000)⟩, ⟨356, false, (421857/1000000)⟩, ⟨236, true, (60131/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [62, 86, 89, 24, 32, 42, 5], ⟨679, true, (197763/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [61, 78, 34, 90, 36, 71], ⟨78, false, (245251/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [62, 79, 35, 91, 9, 96, 32], ⟨267, true, (111227/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [62, 60, 85, 89, 16, 21, 33], ⟨278, true, (24641/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 31, 86, 87, 100, 5], ⟨247, true, (16727/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [61, 4, 85, 87, 45, 12, 25], ⟨237, true, (155553/1000000)⟩⟩, ⟨.polynomial 56, [110, 109, 8], ⟨34, true, (383121/1000000)⟩⟩, ⟨.polynomial 57, [111, 10, 95], ⟨13, true, (40197/125000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (40197/125000)⟩, ⟨34, true, (383121/1000000)⟩, ⟨237, true, (155553/1000000)⟩, ⟨247, true, (16727/125000)⟩, ⟨278, true, (24641/125000)⟩, ⟨267, true, (111227/1000000)⟩, ⟨78, false, (245251/500000)⟩, ⟨679, true, (197763/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨13, true, (40197/125000)⟩, ⟨34, true, (383121/1000000)⟩, ⟨237, true, (155553/1000000)⟩, ⟨247, true, (16727/125000)⟩, ⟨278, true, (24641/125000)⟩, ⟨267, true, (111227/1000000)⟩, ⟨78, false, (245251/500000)⟩, ⟨679, true, (197763/1000000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨16, true, (16947/125000)⟩, ⟨579, true, (128371/1000000)⟩, ⟨569, true, (249029/1000000)⟩, ⟨356, false, (421857/1000000)⟩, ⟨236, true, (60131/500000)⟩, ⟨568, true, (193459/500000)⟩, ⟨169, true, (102223/1000000)⟩, ⟨367, true, (146059/1000000)⟩, ⟨356, true, (13071/62500)⟩, ⟨28, true, (153837/1000000)⟩, ⟨248, true, (73241/500000)⟩, ⟨146, true, (102561/250000)⟩, ⟨358, true, (82257/250000)⟩, ⟨48, true, (179667/500000)⟩, ⟨14, true, (492183/1000000)⟩, ⟨257, true, (17609/125000)⟩, ⟨369, true, (14279/125000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨15, false, (292870372543/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 33, 40, 42, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 74, [77, 72, 16], ⟨37, true, (332059/1000000)⟩⟩, ⟨.polynomial 59, [14, 67, 62], ⟨123, true, (153131/500000)⟩⟩, ⟨.polynomial 60, [15, 67, 27], ⟨239, true, (163747/500000)⟩⟩, ⟨.polynomial 61, [6, 27, 62], ⟨245, true, (45961/125000)⟩⟩, ⟨.polynomial 75, [28, 8, 54], ⟨258, true, (431/1000)⟩⟩, ⟨.polynomial 62, [72, 70, 16], ⟨259, true, (435029/1000000)⟩⟩, ⟨.polynomial 64, [61, 59, 13], ⟨469, true, (383763/1000000)⟩⟩, ⟨.polynomial 65, [38, 78, 81, 79, 13], ⟨56, true, (178097/1000000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (178097/1000000)⟩, ⟨469, true, (383763/1000000)⟩, ⟨259, true, (435029/1000000)⟩, ⟨258, true, (431/1000)⟩, ⟨245, true, (45961/125000)⟩, ⟨239, true, (163747/500000)⟩, ⟨123, true, (153131/500000)⟩, ⟨37, true, (332059/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 3, [6, 27, 78, 77, 44], ⟨234, true, (134799/1000000)⟩⟩, ⟨.polynomial 4, [5, 74, 77, 76, 46], ⟨246, true, (145511/1000000)⟩⟩, ⟨.polynomial 67, [79, 65, 0, 66, 18], ⟨247, true, (133817/1000000)⟩⟩, ⟨.polynomial 12, [11, 62, 84, 74, 55], ⟨139, true, (4219/31250)⟩⟩, ⟨.polynomial 14, [30, 33, 86, 82, 50], ⟨38, true, (4403/31250)⟩⟩, ⟨.polynomial 16, [75, 35, 63, 14, 34, 88, 58], ⟨378, true, (144417/1000000)⟩⟩, ⟨.polynomial 22, [75, 82, 29, 5, 2, 4, 55], ⟨369, true, (57233/500000)⟩⟩, ⟨.polynomial 23, [91, 10, 86, 11, 37, 82, 63], ⟨468, true, (88049/500000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (88049/500000)⟩, ⟨369, true, (57233/500000)⟩, ⟨378, true, (144417/1000000)⟩, ⟨38, true, (4403/31250)⟩, ⟨139, true, (4219/31250)⟩, ⟨247, true, (133817/1000000)⟩, ⟨246, true, (145511/1000000)⟩, ⟨234, true, (134799/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [37, 95, 90, 29, 3, 83, 63], ⟨268, true, (157651/1000000)⟩⟩, ⟨.polynomial 69, [77, 82, 37, 11, 45, 44, 57], ⟨156, true, (64923/250000)⟩⟩, ⟨.polynomial 25, [41, 80, 74, 96, 93, 81, 53], ⟨17, true, (307487/1000000)⟩⟩, ⟨.polynomial 27, [39, 81, 74, 82, 75, 36, 54], ⟨167, true, (226951/1000000)⟩⟩, ⟨.polynomial 28, [75, 41, 74, 37, 4, 82, 55], ⟨678, true, (35297/250000)⟩⟩, ⟨.polynomial 77, [102, 35, 91, 13, 8, 88, 33], ⟨28, true, (7781/50000)⟩⟩, ⟨.polynomial 71, [13, 32, 90, 84, 19, 81, 56], ⟨257, true, (141767/1000000)⟩⟩, ⟨.polynomial 76, [24, 73, 98, 44, 22, 81, 66], ⟨347, true, (28129/250000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (28129/250000)⟩, ⟨257, true, (141767/1000000)⟩, ⟨28, true, (7781/50000)⟩, ⟨678, true, (35297/250000)⟩, ⟨167, true, (226951/1000000)⟩, ⟨17, true, (307487/1000000)⟩, ⟨156, true, (64923/250000)⟩, ⟨268, true, (157651/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 32, [45, 33, 98, 85, 11, 6, 71], ⟨168, true, (180679/1000000)⟩⟩, ⟨.polynomial 39, [100, 6, 81], ⟨14, true, (493487/1000000)⟩⟩, ⟨.polynomial 40, [102, 97, 10], ⟨48, true, (181049/500000)⟩⟩, ⟨.polynomial 42, [36, 98, 2], ⟨18, true, (81851/200000)⟩⟩, ⟨.polynomial 43, [41, 93, 13], ⟨239, true, (20483/62500)⟩⟩, ⟨.polynomial 44, [18, 6, 88], ⟨245, true, (46073/125000)⟩⟩, ⟨.polynomial 46, [7, 34, 80], ⟨258, true, (86379/200000)⟩⟩, ⟨.polynomial 47, [97, 36, 11], ⟨127, true, (215589/500000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (215589/500000)⟩, ⟨258, true, (86379/200000)⟩, ⟨245, true, (46073/125000)⟩, ⟨239, true, (20483/62500)⟩, ⟨18, true, (81851/200000)⟩, ⟨48, true, (181049/500000)⟩, ⟨14, true, (493487/1000000)⟩, ⟨168, true, (180679/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [8, 94, 91], ⟨345, true, (74629/250000)⟩⟩, ⟨.polynomial 49, [95, 19, 83], ⟨358, true, (330417/1000000)⟩⟩, ⟨.polynomial 50, [90, 89, 14], ⟨146, true, (412951/1000000)⟩⟩, ⟨.polynomial 51, [8, 84], ⟨248, true, (147609/1000000)⟩⟩, ⟨.polynomial 73, [50, 69], ⟨356, true, (210759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [85, 104, 29, 116, 36, 39, 99], ⟨367, true, (147569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [84, 99, 47, 115, 112, 4, 90], ⟨568, true, (9681/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 14, 110, 48, 120, 37, 109], ⟨236, true, (15039/125000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (15039/125000)⟩, ⟨568, true, (9681/25000)⟩, ⟨367, true, (147569/1000000)⟩, ⟨356, true, (210759/1000000)⟩, ⟨248, true, (147609/1000000)⟩, ⟨146, true, (412951/1000000)⟩, ⟨358, true, (330417/1000000)⟩, ⟨345, true, (74629/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨236, true, (15039/125000)⟩, ⟨568, true, (9681/25000)⟩, ⟨367, true, (147569/1000000)⟩, ⟨356, true, (210759/1000000)⟩, ⟨248, true, (147609/1000000)⟩, ⟨146, true, (412951/1000000)⟩, ⟨358, true, (330417/1000000)⟩, ⟨345, true, (74629/250000)⟩, ⟨127, true, (215589/500000)⟩, ⟨258, true, (86379/200000)⟩, ⟨245, true, (46073/125000)⟩, ⟨239, true, (20483/62500)⟩, ⟨18, true, (81851/200000)⟩, ⟨48, true, (181049/500000)⟩, ⟨14, true, (493487/1000000)⟩, ⟨168, true, (180679/1000000)⟩, ⟨347, true, (28129/250000)⟩, ⟨257, true, (141767/1000000)⟩, ⟨28, true, (7781/50000)⟩, ⟨678, true, (35297/250000)⟩, ⟨167, true, (226951/1000000)⟩, ⟨17, true, (307487/1000000)⟩, ⟨156, true, (64923/250000)⟩, ⟨268, true, (157651/1000000)⟩, ⟨369, true, (57233/500000)⟩, ⟨378, true, (144417/1000000)⟩, ⟨38, true, (4403/31250)⟩, ⟨247, true, (133817/1000000)⟩, ⟨246, true, (145511/1000000)⟩, ⟨234, true, (134799/1000000)⟩, ⟨469, true, (383763/1000000)⟩, ⟨259, true, (435029/1000000)⟩, ⟨78, false, (245251/500000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 46, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [32, 19, 78, 79, 21, 12], ⟨16, true, (27179/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [33, 20, 79, 80, 55, 70, 7], ⟨356, false, (105117/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 7, 75, 30, 33, 66, 60], ⟨569, true, (258029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 66, 11, 30, 34, 67, 61], ⟨579, true, (65083/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [51, 26, 77, 78, 33, 11, 75], ⟨346, true, (99053/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [50, 2, 77, 79, 15, 80], ⟨246, true, (72817/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [49, 72, 75, 22, 30, 36, 3], ⟨679, true, (202031/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [48, 64, 32, 76, 33, 58], ⟨78, false, (490279/1000000)⟩⟩]
def state32 : List Endpoint := [⟨78, false, (490279/1000000)⟩, ⟨679, true, (202031/1000000)⟩, ⟨246, true, (72817/500000)⟩, ⟨346, true, (99053/500000)⟩, ⟨579, true, (65083/500000)⟩, ⟨569, true, (258029/1000000)⟩, ⟨356, false, (105117/250000)⟩, ⟨16, true, (27179/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [49, 65, 33, 77, 8, 82, 31], ⟨267, true, (55681/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [49, 47, 71, 75, 13, 18, 32], ⟨278, true, (199301/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [43, 30, 72, 73, 86, 4], ⟨247, true, (33459/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [48, 4, 71, 73, 40, 11, 22], ⟨237, true, (78067/500000)⟩⟩, ⟨.polynomial 56, [96, 95, 7], ⟨34, true, (192053/500000)⟩⟩, ⟨.polynomial 74, [97, 92, 15], ⟨37, true, (333569/1000000)⟩⟩, ⟨.polynomial 78, [13, 92, 29], ⟨18, true, (204787/500000)⟩⟩, ⟨.polynomial 59, [15, 88, 83], ⟨123, true, (38289/125000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (38289/125000)⟩, ⟨18, true, (204787/500000)⟩, ⟨37, true, (333569/1000000)⟩, ⟨34, true, (192053/500000)⟩, ⟨237, true, (78067/500000)⟩, ⟨247, true, (33459/250000)⟩, ⟨278, true, (199301/1000000)⟩, ⟨267, true, (55681/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [16, 88, 40], ⟨239, true, (163889/500000)⟩⟩, ⟨.polynomial 61, [6, 34, 83], ⟨245, true, (368603/1000000)⟩⟩, ⟨.polynomial 75, [35, 8, 75], ⟨258, true, (108517/250000)⟩⟩, ⟨.polynomial 62, [93, 91, 16], ⟨259, true, (444029/1000000)⟩⟩, ⟨.polynomial 64, [82, 80, 13], ⟨469, true, (388031/1000000)⟩⟩, ⟨.polynomial 65, [60, 99, 102, 100, 13], ⟨56, true, (89089/500000)⟩⟩, ⟨.polynomial 79, [43, 100, 7, 101, 14], ⟨16, true, (136017/1000000)⟩⟩, ⟨.polynomial 3, [7, 27, 100, 99, 67], ⟨234, true, (135233/1000000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (135233/1000000)⟩, ⟨16, true, (136017/1000000)⟩, ⟨56, true, (89089/500000)⟩, ⟨469, true, (388031/1000000)⟩, ⟨259, true, (444029/1000000)⟩, ⟨258, true, (108517/250000)⟩, ⟨245, true, (368603/1000000)⟩, ⟨239, true, (163889/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 4, [6, 96, 99, 98, 69], ⟨246, true, (36409/250000)⟩⟩, ⟨.polynomial 67, [101, 87, 0, 88, 58], ⟨247, true, (133837/1000000)⟩⟩, ⟨.polynomial 14, [44, 32, 107, 103, 72], ⟨38, true, (70939/500000)⟩⟩, ⟨.polynomial 16, [96, 40, 84, 14, 33, 109, 79], ⟨378, true, (145109/1000000)⟩⟩, ⟨.polynomial 23, [111, 9, 106, 10, 41, 102, 83], ⟨468, true, (44281/250000)⟩⟩, ⟨.polynomial 24, [35, 115, 110, 29, 2, 103, 83], ⟨268, true, (157967/1000000)⟩⟩, ⟨.polynomial 69, [97, 102, 35, 10, 66, 65, 78], ⟨156, true, (53061/200000)⟩⟩, ⟨.polynomial 25, [45, 100, 94, 116, 113, 101, 74], ⟨17, true, (61549/200000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (61549/200000)⟩, ⟨156, true, (53061/200000)⟩, ⟨268, true, (157967/1000000)⟩, ⟨468, true, (44281/250000)⟩, ⟨378, true, (145109/1000000)⟩, ⟨38, true, (70939/500000)⟩, ⟨247, true, (133837/1000000)⟩, ⟨246, true, (36409/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨17, true, (61549/200000)⟩, ⟨156, true, (53061/200000)⟩, ⟨268, true, (157967/1000000)⟩, ⟨468, true, (44281/250000)⟩, ⟨378, true, (145109/1000000)⟩, ⟨38, true, (70939/500000)⟩, ⟨247, true, (133837/1000000)⟩, ⟨246, true, (36409/250000)⟩, ⟨234, true, (135233/1000000)⟩, ⟨16, true, (136017/1000000)⟩, ⟨56, true, (89089/500000)⟩, ⟨469, true, (388031/1000000)⟩, ⟨259, true, (444029/1000000)⟩, ⟨239, true, (163889/500000)⟩, ⟨123, true, (38289/125000)⟩, ⟨37, true, (333569/1000000)⟩, ⟨34, true, (192053/500000)⟩, ⟨237, true, (78067/500000)⟩, ⟨278, true, (199301/1000000)⟩, ⟨267, true, (55681/500000)⟩, ⟨78, false, (490279/1000000)⟩, ⟨346, true, (99053/500000)⟩, ⟨579, true, (65083/500000)⟩, ⟨356, false, (105117/250000)⟩, ⟨236, true, (15039/125000)⟩, ⟨568, true, (9681/25000)⟩, ⟨356, true, (210759/1000000)⟩, ⟨146, true, (412951/1000000)⟩, ⟨358, true, (330417/1000000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 22, 23, 24, 27, 28, 30, 32, 33, 35, 37, 38, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [27, 65, 58, 66, 59, 26, 39], ⟨167, true, (227807/1000000)⟩⟩, ⟨.polynomial 28, [59, 29, 58, 27, 4, 66, 40], ⟨678, true, (70993/500000)⟩⟩, ⟨.polynomial 80, [32, 26, 33, 23, 73, 66, 47], ⟨369, true, (7161/62500)⟩⟩, ⟨.polynomial 77, [87, 28, 76, 13, 8, 73, 26], ⟨28, true, (156441/1000000)⟩⟩, ⟨.polynomial 71, [12, 26, 75, 69, 17, 66, 42], ⟨257, true, (142177/1000000)⟩⟩, ⟨.polynomial 76, [21, 58, 83, 33, 20, 66, 52], ⟨347, true, (22587/200000)⟩⟩, ⟨.polynomial 32, [34, 15, 83, 70, 11, 7, 56], ⟨168, true, (182397/1000000)⟩⟩, ⟨.polynomial 39, [85, 7, 66], ⟨14, true, (98749/200000)⟩⟩]
def state36 : List Endpoint := [⟨14, true, (98749/200000)⟩, ⟨168, true, (182397/1000000)⟩, ⟨347, true, (22587/200000)⟩, ⟨257, true, (142177/1000000)⟩, ⟨28, true, (156441/1000000)⟩, ⟨369, true, (7161/62500)⟩, ⟨678, true, (70993/500000)⟩, ⟨167, true, (227807/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [87, 82, 11], ⟨48, true, (90781/250000)⟩⟩, ⟨.polynomial 42, [18, 83, 2], ⟨18, true, (205707/500000)⟩⟩, ⟨.polynomial 43, [34, 78, 7], ⟨239, true, (20493/62500)⟩⟩, ⟨.polynomial 44, [17, 6, 73], ⟨245, true, (184507/500000)⟩⟩, ⟨.polynomial 46, [7, 30, 65], ⟨258, true, (217239/500000)⟩⟩, ⟨.polynomial 47, [82, 32, 12], ⟨127, true, (432169/1000000)⟩⟩, ⟨.polynomial 48, [8, 79, 76], ⟨345, true, (59787/200000)⟩⟩, ⟨.polynomial 49, [80, 19, 68], ⟨358, true, (331109/1000000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (331109/1000000)⟩, ⟨345, true, (59787/200000)⟩, ⟨127, true, (432169/1000000)⟩, ⟨258, true, (217239/500000)⟩, ⟨245, true, (184507/500000)⟩, ⟨239, true, (20493/62500)⟩, ⟨18, true, (205707/500000)⟩, ⟨48, true, (90781/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [75, 74, 15], ⟨146, true, (413807/1000000)⟩⟩, ⟨.polynomial 51, [8, 69], ⟨248, true, (148027/1000000)⟩⟩, ⟨.polynomial 73, [43, 55], ⟨356, true, (42187/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [70, 89, 29, 101, 34, 36, 84], ⟨367, true, (18497/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 84, 29, 100, 97, 4, 75], ⟨568, true, (193701/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 14, 95, 30, 105, 35, 94], ⟨236, true, (60159/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [42, 20, 96, 97, 22, 12], ⟨16, true, (27283/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [43, 21, 97, 98, 73, 88, 7], ⟨356, false, (420161/1000000)⟩⟩]
def state38 : List Endpoint := [⟨356, false, (420161/1000000)⟩, ⟨16, true, (27283/200000)⟩, ⟨236, true, (60159/500000)⟩, ⟨568, true, (193701/500000)⟩, ⟨367, true, (18497/125000)⟩, ⟨356, true, (42187/200000)⟩, ⟨248, true, (148027/1000000)⟩, ⟨146, true, (413807/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 7, 93, 31, 36, 84, 78], ⟨569, true, (262723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 84, 11, 31, 37, 85, 79], ⟨579, true, (16393/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [69, 27, 95, 96, 34, 11, 93], ⟨346, true, (39697/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [68, 2, 95, 97, 15, 98], ⟨246, true, (145693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [67, 90, 93, 22, 25, 39, 3], ⟨679, true, (204191/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [66, 82, 33, 94, 34, 76], ⟨78, false, (245041/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [67, 83, 34, 95, 8, 100, 32], ⟨267, true, (55713/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [67, 65, 89, 93, 13, 18, 33], ⟨278, true, (200081/1000000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (200081/1000000)⟩, ⟨267, true, (55713/500000)⟩, ⟨78, false, (245041/500000)⟩, ⟨679, true, (204191/1000000)⟩, ⟨246, true, (145693/1000000)⟩, ⟨346, true, (39697/200000)⟩, ⟨579, true, (16393/125000)⟩, ⟨569, true, (262723/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨278, true, (200081/1000000)⟩, ⟨267, true, (55713/500000)⟩, ⟨78, false, (245041/500000)⟩, ⟨679, true, (204191/1000000)⟩, ⟨246, true, (145693/1000000)⟩, ⟨346, true, (39697/200000)⟩, ⟨579, true, (16393/125000)⟩, ⟨569, true, (262723/1000000)⟩, ⟨356, false, (420161/1000000)⟩, ⟨16, true, (27283/200000)⟩, ⟨236, true, (60159/500000)⟩, ⟨568, true, (193701/500000)⟩, ⟨367, true, (18497/125000)⟩, ⟨356, true, (42187/200000)⟩, ⟨248, true, (148027/1000000)⟩, ⟨146, true, (413807/1000000)⟩, ⟨358, true, (331109/1000000)⟩, ⟨239, true, (20493/62500)⟩, ⟨48, true, (90781/250000)⟩, ⟨14, true, (98749/200000)⟩, ⟨168, true, (182397/1000000)⟩, ⟨257, true, (142177/1000000)⟩, ⟨28, true, (156441/1000000)⟩, ⟨369, true, (7161/62500)⟩, ⟨167, true, (227807/1000000)⟩, ⟨17, true, (61549/200000)⟩, ⟨234, true, (135233/1000000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 23, 24, 25, 27, 28, 29, 31, 32, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [27, 24, 56, 57, 70, 4], ⟨247, true, (66923/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [32, 4, 55, 57, 27, 11, 18], ⟨237, true, (31271/200000)⟩⟩, ⟨.polynomial 56, [80, 79, 7], ⟨34, true, (76897/200000)⟩⟩, ⟨.polynomial 74, [81, 76, 15], ⟨37, true, (41747/125000)⟩⟩, ⟨.polynomial 78, [13, 76, 24], ⟨18, true, (102953/250000)⟩⟩, ⟨.polynomial 59, [15, 72, 67], ⟨123, true, (153159/500000)⟩⟩, ⟨.polynomial 60, [16, 72, 29], ⟨239, true, (163947/500000)⟩⟩, ⟨.polynomial 61, [6, 28, 67], ⟨245, true, (369023/1000000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (369023/1000000)⟩, ⟨239, true, (163947/500000)⟩, ⟨123, true, (153159/500000)⟩, ⟨18, true, (102953/250000)⟩, ⟨37, true, (41747/125000)⟩, ⟨34, true, (76897/200000)⟩, ⟨237, true, (31271/200000)⟩, ⟨247, true, (66923/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 75, [29, 8, 59], ⟨258, true, (217629/500000)⟩⟩, ⟨.polynomial 62, [77, 75, 16], ⟨259, true, (448723/1000000)⟩⟩, ⟨.polynomial 64, [66, 64, 13], ⟨469, true, (390191/1000000)⟩⟩, ⟨.polynomial 65, [44, 83, 86, 84, 13], ⟨56, true, (713/4000)⟩⟩, ⟨.polynomial 79, [37, 84, 7, 85, 14], ⟨16, true, (68273/500000)⟩⟩, ⟨.polynomial 3, [7, 27, 84, 83, 51], ⟨234, true, (4231/31250)⟩⟩, ⟨.polynomial 4, [6, 80, 83, 82, 53], ⟨246, true, (72847/500000)⟩⟩, ⟨.polynomial 14, [37, 31, 90, 86, 55], ⟨38, true, (142343/1000000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (142343/1000000)⟩, ⟨246, true, (72847/500000)⟩, ⟨234, true, (4231/31250)⟩, ⟨16, true, (68273/500000)⟩, ⟨56, true, (713/4000)⟩, ⟨469, true, (390191/1000000)⟩, ⟨259, true, (448723/1000000)⟩, ⟨258, true, (217629/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [79, 34, 67, 13, 32, 92, 62], ⟨378, true, (9087/62500)⟩⟩, ⟨.polynomial 23, [94, 8, 89, 9, 35, 85, 66], ⟨468, true, (7101/40000)⟩⟩, ⟨.polynomial 24, [34, 98, 93, 28, 2, 86, 66], ⟨268, true, (79053/500000)⟩⟩, ⟨.polynomial 69, [80, 85, 34, 9, 49, 48, 61], ⟨156, true, (4187/15625)⟩⟩, ⟨.polynomial 25, [39, 83, 77, 99, 96, 84, 57], ⟨17, true, (76949/250000)⟩⟩, ⟨.polynomial 27, [36, 84, 77, 85, 78, 34, 58], ⟨167, true, (228011/1000000)⟩⟩, ⟨.polynomial 28, [78, 38, 77, 35, 4, 85, 59], ⟨678, true, (142237/1000000)⟩⟩, ⟨.polynomial 80, [51, 33, 52, 28, 92, 85, 66], ⟨369, true, (57311/500000)⟩⟩]
def state42 : List Endpoint := [⟨369, true, (57311/500000)⟩, ⟨678, true, (142237/1000000)⟩, ⟨167, true, (228011/1000000)⟩, ⟨17, true, (76949/250000)⟩, ⟨156, true, (4187/15625)⟩, ⟨268, true, (79053/500000)⟩, ⟨468, true, (7101/40000)⟩, ⟨378, true, (9087/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 77, [106, 35, 95, 12, 8, 92, 32], ⟨28, true, (15671/100000)⟩⟩, ⟨.polynomial 71, [11, 31, 94, 88, 18, 85, 61], ⟨257, true, (8899/62500)⟩⟩, ⟨.polynomial 76, [23, 77, 102, 42, 22, 85, 71], ⟨347, true, (56547/500000)⟩⟩, ⟨.polynomial 32, [43, 14, 102, 89, 11, 7, 75], ⟨168, true, (183353/1000000)⟩⟩, ⟨.polynomial 39, [104, 7, 85], ⟨14, true, (123449/250000)⟩⟩, ⟨.polynomial 40, [106, 101, 11], ⟨48, true, (14541/40000)⟩⟩, ⟨.polynomial 42, [17, 102, 2], ⟨18, true, (412899/1000000)⟩⟩, ⟨.polynomial 43, [41, 97, 7], ⟨239, true, (16397/50000)⟩⟩]
def state43 : List Endpoint := [⟨239, true, (16397/50000)⟩, ⟨18, true, (412899/1000000)⟩, ⟨48, true, (14541/40000)⟩, ⟨14, true, (123449/250000)⟩, ⟨168, true, (183353/1000000)⟩, ⟨347, true, (56547/500000)⟩, ⟨257, true, (8899/62500)⟩, ⟨28, true, (15671/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [31, 6, 92], ⟨245, true, (36923/100000)⟩⟩, ⟨.polynomial 46, [7, 33, 84], ⟨258, true, (87093/200000)⟩⟩, ⟨.polynomial 47, [101, 35, 12], ⟨127, true, (432437/1000000)⟩⟩, ⟨.polynomial 48, [8, 98, 95], ⟨345, true, (149547/500000)⟩⟩, ⟨.polynomial 49, [99, 19, 87], ⟨358, true, (5178/15625)⟩⟩, ⟨.polynomial 50, [94, 93, 15], ⟨146, true, (414011/1000000)⟩⟩, ⟨.polynomial 51, [8, 88], ⟨248, true, (14819/100000)⟩⟩, ⟨.polynomial 73, [50, 74], ⟨356, true, (211023/1000000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (211023/1000000)⟩, ⟨248, true, (14819/100000)⟩, ⟨146, true, (414011/1000000)⟩, ⟨358, true, (5178/15625)⟩, ⟨345, true, (149547/500000)⟩, ⟨127, true, (432437/1000000)⟩, ⟨258, true, (87093/200000)⟩, ⟨245, true, (36923/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨356, true, (211023/1000000)⟩, ⟨248, true, (14819/100000)⟩, ⟨146, true, (414011/1000000)⟩, ⟨358, true, (5178/15625)⟩, ⟨345, true, (149547/500000)⟩, ⟨127, true, (432437/1000000)⟩, ⟨258, true, (87093/200000)⟩, ⟨245, true, (36923/100000)⟩, ⟨239, true, (16397/50000)⟩, ⟨18, true, (412899/1000000)⟩, ⟨48, true, (14541/40000)⟩, ⟨14, true, (123449/250000)⟩, ⟨168, true, (183353/1000000)⟩, ⟨347, true, (56547/500000)⟩, ⟨257, true, (8899/62500)⟩, ⟨28, true, (15671/100000)⟩, ⟨369, true, (57311/500000)⟩, ⟨678, true, (142237/1000000)⟩, ⟨167, true, (228011/1000000)⟩, ⟨17, true, (76949/250000)⟩, ⟨156, true, (4187/15625)⟩, ⟨268, true, (79053/500000)⟩, ⟨378, true, (9087/62500)⟩, ⟨38, true, (142343/1000000)⟩, ⟨246, true, (72847/500000)⟩, ⟨234, true, (4231/31250)⟩, ⟨16, true, (68273/500000)⟩, ⟨56, true, (713/4000)⟩, ⟨469, true, (390191/1000000)⟩, ⟨259, true, (448723/1000000)⟩, ⟨123, true, (153159/500000)⟩, ⟨37, true, (41747/125000)⟩, ⟨237, true, (31271/200000)⟩, ⟨247, true, (66923/500000)⟩, ⟨78, false, (245041/500000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨18, false, (363083/500000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 34, 36, 38, 39, 42, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [57, 76, 27, 88, 31, 32, 71], ⟨367, true, (14811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 71, 27, 87, 84, 4, 62], ⟨568, true, (38747/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 14, 82, 28, 92, 32, 81], ⟨236, true, (120319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [37, 20, 83, 84, 22, 12], ⟨16, true, (68381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [38, 21, 84, 85, 60, 75, 7], ⟨356, false, (26247/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 7, 80, 29, 34, 71, 65], ⟨569, true, (265077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 71, 11, 39, 35, 72, 66], ⟨579, true, (65827/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [56, 27, 82, 83, 32, 11, 80], ⟨346, true, (6207/31250)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (6207/31250)⟩, ⟨579, true, (65827/500000)⟩, ⟨569, true, (265077/1000000)⟩, ⟨356, false, (26247/62500)⟩, ⟨16, true, (68381/500000)⟩, ⟨236, true, (120319/1000000)⟩, ⟨568, true, (38747/100000)⟩, ⟨367, true, (14811/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [55, 2, 82, 84, 15, 85], ⟨246, true, (72861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [54, 77, 80, 22, 25, 37, 3], ⟨679, true, (10263/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [53, 69, 32, 81, 33, 63], ⟨78, false, (48999/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [54, 70, 33, 82, 8, 87, 32], ⟨267, true, (55727/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [54, 52, 76, 80, 13, 18, 33], ⟨278, true, (3131/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [48, 31, 77, 78, 91, 4], ⟨247, true, (2677/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [53, 4, 76, 78, 39, 11, 22], ⟨237, true, (156441/1000000)⟩⟩, ⟨.polynomial 56, [101, 100, 7], ⟨34, true, (24039/62500)⟩⟩]
def state46 : List Endpoint := [⟨34, true, (24039/62500)⟩, ⟨237, true, (156441/1000000)⟩, ⟨247, true, (2677/20000)⟩, ⟨278, true, (3131/15625)⟩, ⟨267, true, (55727/500000)⟩, ⟨78, false, (48999/100000)⟩, ⟨679, true, (10263/50000)⟩, ⟨246, true, (72861/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 74, [102, 97, 15], ⟨37, true, (33411/100000)⟩⟩, ⟨.polynomial 78, [13, 97, 29], ⟨18, true, (82623/200000)⟩⟩, ⟨.polynomial 59, [15, 93, 88], ⟨123, true, (306319/1000000)⟩⟩, ⟨.polynomial 60, [16, 93, 35], ⟨239, true, (327941/1000000)⟩⟩, ⟨.polynomial 61, [6, 34, 88], ⟨245, true, (184617/500000)⟩⟩, ⟨.polynomial 75, [35, 8, 80], ⟨258, true, (54471/125000)⟩⟩, ⟨.polynomial 62, [98, 96, 16], ⟨259, true, (451077/1000000)⟩⟩, ⟨.polynomial 64, [87, 85, 13], ⟨469, true, (19563/50000)⟩⟩]
def state47 : List Endpoint := [⟨469, true, (19563/50000)⟩, ⟨259, true, (451077/1000000)⟩, ⟨258, true, (54471/125000)⟩, ⟨245, true, (184617/500000)⟩, ⟨239, true, (327941/1000000)⟩, ⟨123, true, (306319/1000000)⟩, ⟨18, true, (82623/200000)⟩, ⟨37, true, (33411/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨469, true, (19563/50000)⟩, ⟨259, true, (451077/1000000)⟩, ⟨258, true, (54471/125000)⟩, ⟨245, true, (184617/500000)⟩, ⟨239, true, (327941/1000000)⟩, ⟨123, true, (306319/1000000)⟩, ⟨18, true, (82623/200000)⟩, ⟨37, true, (33411/100000)⟩, ⟨34, true, (24039/62500)⟩, ⟨237, true, (156441/1000000)⟩, ⟨278, true, (3131/15625)⟩, ⟨267, true, (55727/500000)⟩, ⟨78, false, (48999/100000)⟩, ⟨346, true, (6207/31250)⟩, ⟨579, true, (65827/500000)⟩, ⟨356, false, (26247/62500)⟩, ⟨236, true, (120319/1000000)⟩, ⟨568, true, (38747/100000)⟩, ⟨356, true, (211023/1000000)⟩, ⟨248, true, (14819/100000)⟩, ⟨146, true, (414011/1000000)⟩, ⟨358, true, (5178/15625)⟩, ⟨48, true, (14541/40000)⟩, ⟨14, true, (123449/250000)⟩, ⟨28, true, (15671/100000)⟩, ⟨17, true, (76949/250000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 19, 21, 22, 24, 25, 26, 27, 34, 35, 39, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [32, 70, 73, 71, 12], ⟨56, true, (178283/1000000)⟩⟩, ⟨.polynomial 79, [26, 71, 7, 72, 13], ⟨16, true, (34207/250000)⟩⟩, ⟨.polynomial 3, [7, 21, 71, 70, 39], ⟨234, true, (67727/500000)⟩⟩, ⟨.polynomial 4, [6, 67, 70, 69, 41], ⟨246, true, (145723/1000000)⟩⟩, ⟨.polynomial 67, [72, 58, 0, 59, 30], ⟨247, true, (133851/1000000)⟩⟩, ⟨.polynomial 14, [29, 26, 78, 74, 44], ⟨38, true, (71253/500000)⟩⟩, ⟨.polynomial 16, [67, 28, 55, 14, 27, 80, 50], ⟨378, true, (145503/1000000)⟩⟩, ⟨.polynomial 23, [82, 9, 77, 10, 29, 73, 54], ⟨468, true, (35539/200000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (35539/200000)⟩, ⟨378, true, (145503/1000000)⟩, ⟨38, true, (71253/500000)⟩, ⟨247, true, (133851/1000000)⟩, ⟨246, true, (145723/1000000)⟩, ⟨234, true, (67727/500000)⟩, ⟨16, true, (34207/250000)⟩, ⟨56, true, (178283/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 24, [29, 86, 81, 24, 2, 74, 54], ⟨268, true, (79079/500000)⟩⟩, ⟨.polynomial 69, [68, 73, 29, 10, 38, 37, 50], ⟨156, true, (269191/1000000)⟩⟩, ⟨.polynomial 25, [33, 71, 65, 87, 84, 72, 46], ⟨17, true, (153903/500000)⟩⟩, ⟨.polynomial 27, [31, 72, 65, 73, 66, 29, 47], ⟨167, true, (228069/1000000)⟩⟩, ⟨.polynomial 28, [66, 33, 65, 30, 4, 73, 48], ⟨678, true, (17793/125000)⟩⟩, ⟨.polynomial 80, [40, 29, 41, 26, 80, 73, 55], ⟨369, true, (114639/1000000)⟩⟩, ⟨.polynomial 77, [94, 31, 83, 13, 8, 80, 29], ⟨28, true, (78423/500000)⟩⟩, ⟨.polynomial 71, [12, 29, 82, 76, 19, 73, 50], ⟨257, true, (142487/1000000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (142487/1000000)⟩, ⟨28, true, (78423/500000)⟩, ⟨369, true, (114639/1000000)⟩, ⟨678, true, (17793/125000)⟩, ⟨167, true, (228069/1000000)⟩, ⟨17, true, (153903/500000)⟩, ⟨156, true, (269191/1000000)⟩, ⟨268, true, (79079/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 76, [24, 65, 90, 37, 23, 73, 59], ⟨347, true, (56577/500000)⟩⟩, ⟨.polynomial 32, [38, 15, 90, 77, 11, 7, 63], ⟨168, true, (183787/1000000)⟩⟩, ⟨.polynomial 39, [92, 7, 73], ⟨14, true, (246903/500000)⟩⟩, ⟨.polynomial 40, [94, 89, 11], ⟨48, true, (72739/200000)⟩⟩, ⟨.polynomial 42, [18, 90, 2], ⟨18, true, (82723/200000)⟩⟩, ⟨.polynomial 43, [37, 85, 7], ⟨239, true, (163979/500000)⟩⟩, ⟨.polynomial 44, [17, 6, 80], ⟨245, true, (184669/500000)⟩⟩, ⟨.polynomial 46, [7, 33, 72], ⟨258, true, (435871/1000000)⟩⟩]
def state50 : List Endpoint := [⟨258, true, (435871/1000000)⟩, ⟨245, true, (184669/500000)⟩, ⟨239, true, (163979/500000)⟩, ⟨18, true, (82723/200000)⟩, ⟨48, true, (72739/200000)⟩, ⟨14, true, (246903/500000)⟩, ⟨168, true, (183787/1000000)⟩, ⟨347, true, (56577/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [89, 35, 12], ⟨127, true, (432523/1000000)⟩⟩, ⟨.polynomial 48, [8, 86, 83], ⟨345, true, (149577/500000)⟩⟩, ⟨.polynomial 49, [87, 19, 75], ⟨358, true, (331503/1000000)⟩⟩, ⟨.polynomial 50, [82, 81, 15], ⟨146, true, (414069/1000000)⟩⟩, ⟨.polynomial 51, [8, 76], ⟨248, true, (7413/50000)⟩⟩, ⟨.polynomial 73, [46, 63], ⟨356, true, (10553/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [77, 96, 29, 108, 37, 39, 91], ⟨367, true, (148159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [76, 91, 29, 107, 104, 4, 82], ⟨568, true, (387497/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (387497/1000000)⟩, ⟨367, true, (148159/1000000)⟩, ⟨356, true, (10553/50000)⟩, ⟨248, true, (7413/50000)⟩, ⟨146, true, (414069/1000000)⟩, ⟨358, true, (331503/1000000)⟩, ⟨345, true, (149577/500000)⟩, ⟨127, true, (432523/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [44, 19, 102, 103, 21, 11], ⟨16, true, (5477/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [45, 20, 103, 104, 79, 94, 6], ⟨356, false, (209929/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 6, 99, 30, 35, 90, 84], ⟨569, true, (832/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 90, 10, 30, 36, 91, 85], ⟨579, true, (131909/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [76, 26, 101, 102, 33, 10, 99], ⟨346, true, (99339/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [75, 2, 101, 103, 14, 104], ⟨246, true, (145737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [74, 96, 99, 21, 24, 38, 3], ⟨679, true, (10289/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [73, 88, 32, 100, 33, 82], ⟨78, false, (489957/1000000)⟩⟩]
def state52 : List Endpoint := [⟨78, false, (489957/1000000)⟩, ⟨679, true, (10289/50000)⟩, ⟨246, true, (145737/1000000)⟩, ⟨346, true, (99339/500000)⟩, ⟨579, true, (131909/1000000)⟩, ⟨569, true, (832/3125)⟩, ⟨356, false, (209929/500000)⟩, ⟨16, true, (5477/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨78, false, (489957/1000000)⟩, ⟨679, true, (10289/50000)⟩, ⟨246, true, (145737/1000000)⟩, ⟨346, true, (99339/500000)⟩, ⟨579, true, (131909/1000000)⟩, ⟨569, true, (832/3125)⟩, ⟨356, false, (209929/500000)⟩, ⟨16, true, (5477/40000)⟩, ⟨568, true, (387497/1000000)⟩, ⟨367, true, (148159/1000000)⟩, ⟨356, true, (10553/50000)⟩, ⟨248, true, (7413/50000)⟩, ⟨146, true, (414069/1000000)⟩, ⟨358, true, (331503/1000000)⟩, ⟨258, true, (435871/1000000)⟩, ⟨239, true, (163979/500000)⟩, ⟨48, true, (72739/200000)⟩, ⟨14, true, (246903/500000)⟩, ⟨168, true, (183787/1000000)⟩, ⟨257, true, (142487/1000000)⟩, ⟨28, true, (78423/500000)⟩, ⟨167, true, (228069/1000000)⟩, ⟨17, true, (153903/500000)⟩, ⟨268, true, (79079/500000)⟩, ⟨378, true, (145503/1000000)⟩, ⟨234, true, (67727/500000)⟩, ⟨123, true, (306319/1000000)⟩, ⟨236, true, (120319/1000000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267310393309/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 20, 21, 22, 24, 25, 28, 29, 31, 33, 37, 45, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [36, 51, 24, 62, 27, 67, 23], ⟨267, true, (22293/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [36, 34, 56, 60, 12, 15, 24], ⟨278, true, (20051/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [30, 23, 57, 58, 71, 4], ⟨247, true, (133853/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [35, 4, 57, 58, 28, 30, 18], ⟨237, true, (156477/1000000)⟩⟩, ⟨.polynomial 56, [81, 80, 7], ⟨34, true, (192339/500000)⟩⟩, ⟨.polynomial 74, [82, 77, 14], ⟨37, true, (334159/1000000)⟩⟩, ⟨.polynomial 78, [13, 77, 24], ⟨18, true, (25857/62500)⟩⟩, ⟨.polynomial 61, [4, 26, 66], ⟨245, true, (18467/50000)⟩⟩]
def state53 : List Endpoint := [⟨245, true, (18467/50000)⟩, ⟨18, true, (25857/62500)⟩, ⟨37, true, (334159/1000000)⟩, ⟨34, true, (192339/500000)⟩, ⟨237, true, (156477/1000000)⟩, ⟨247, true, (133853/1000000)⟩, ⟨278, true, (20051/100000)⟩, ⟨267, true, (22293/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 75, [27, 6, 59], ⟨258, true, (435997/1000000)⟩⟩, ⟨.polynomial 62, [76, 74, 14], ⟨259, true, (5653/12500)⟩⟩, ⟨.polynomial 64, [65, 64, 11], ⟨469, true, (19589/50000)⟩⟩, ⟨.polynomial 65, [45, 82, 85, 83, 11], ⟨56, true, (35659/200000)⟩⟩, ⟨.polynomial 79, [34, 83, 5, 84, 12], ⟨16, true, (136953/1000000)⟩⟩, ⟨.polynomial 3, [39, 24, 83, 82, 52], ⟨234, true, (3387/25000)⟩⟩, ⟨.polynomial 14, [34, 27, 88, 84, 55], ⟨38, true, (71291/500000)⟩⟩, ⟨.polynomial 16, [77, 31, 66, 10, 28, 90, 61], ⟨378, true, (36387/250000)⟩⟩]
def state54 : List Endpoint := [⟨378, true, (36387/250000)⟩, ⟨38, true, (71291/500000)⟩, ⟨234, true, (3387/25000)⟩, ⟨16, true, (136953/1000000)⟩, ⟨56, true, (35659/200000)⟩, ⟨469, true, (19589/50000)⟩, ⟨259, true, (5653/12500)⟩, ⟨258, true, (435997/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 23, [92, 7, 87, 8, 32, 83, 65], ⟨468, true, (44443/250000)⟩⟩, ⟨.polynomial 24, [30, 96, 91, 44, 2, 84, 65], ⟨268, true, (158179/1000000)⟩⟩, ⟨.polynomial 69, [78, 83, 30, 8, 49, 48, 61], ⟨156, true, (134887/500000)⟩⟩, ⟨.polynomial 25, [36, 81, 75, 97, 94, 82, 57], ⟨17, true, (9619/31250)⟩⟩, ⟨.polynomial 27, [32, 82, 75, 83, 76, 30, 58], ⟨167, true, (228087/1000000)⟩⟩, ⟨.polynomial 80, [50, 48, 51, 24, 89, 82, 65], ⟨369, true, (57323/500000)⟩⟩, ⟨.polynomial 77, [103, 30, 92, 10, 7, 89, 28], ⟨28, true, (156907/1000000)⟩⟩, ⟨.polynomial 71, [9, 27, 91, 85, 38, 82, 60], ⟨257, true, (142537/1000000)⟩⟩]
def state55 : List Endpoint := [⟨257, true, (142537/1000000)⟩, ⟨28, true, (156907/1000000)⟩, ⟨369, true, (57323/500000)⟩, ⟨167, true, (228087/1000000)⟩, ⟨17, true, (9619/31250)⟩, ⟨156, true, (134887/500000)⟩, ⟨268, true, (158179/1000000)⟩, ⟨468, true, (44443/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 76, [19, 75, 99, 37, 18, 82, 69], ⟨347, true, (113177/1000000)⟩⟩, ⟨.polynomial 39, [100, 5, 81], ⟨14, true, (30863/62500)⟩⟩, ⟨.polynomial 40, [102, 97, 9], ⟨48, true, (90943/250000)⟩⟩, ⟨.polynomial 43, [54, 92, 5], ⟨239, true, (65593/200000)⟩⟩, ⟨.polynomial 44, [25, 4, 87], ⟨245, true, (36939/100000)⟩⟩, ⟨.polynomial 46, [5, 27, 80], ⟨258, true, (436047/1000000)⟩⟩, ⟨.polynomial 47, [96, 29, 9], ⟨127, true, (54069/125000)⟩⟩, ⟨.polynomial 48, [6, 93, 90], ⟨345, true, (299177/1000000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (299177/1000000)⟩, ⟨127, true, (54069/125000)⟩, ⟨258, true, (436047/1000000)⟩, ⟨245, true, (36939/100000)⟩, ⟨239, true, (65593/200000)⟩, ⟨48, true, (90943/250000)⟩, ⟨14, true, (30863/62500)⟩, ⟨347, true, (113177/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨345, true, (299177/1000000)⟩, ⟨127, true, (54069/125000)⟩, ⟨258, true, (436047/1000000)⟩, ⟨245, true, (36939/100000)⟩, ⟨239, true, (65593/200000)⟩, ⟨48, true, (90943/250000)⟩, ⟨14, true, (30863/62500)⟩, ⟨347, true, (113177/1000000)⟩, ⟨257, true, (142537/1000000)⟩, ⟨28, true, (156907/1000000)⟩, ⟨369, true, (57323/500000)⟩, ⟨167, true, (228087/1000000)⟩, ⟨156, true, (134887/500000)⟩, ⟨268, true, (158179/1000000)⟩, ⟨378, true, (36387/250000)⟩, ⟨38, true, (71291/500000)⟩, ⟨234, true, (3387/25000)⟩, ⟨16, true, (136953/1000000)⟩, ⟨56, true, (35659/200000)⟩, ⟨469, true, (19589/50000)⟩, ⟨259, true, (5653/12500)⟩, ⟨37, true, (334159/1000000)⟩, ⟨237, true, (156477/1000000)⟩, ⟨247, true, (133853/1000000)⟩, ⟨246, true, (145737/1000000)⟩, ⟨568, true, (387497/1000000)⟩, ⟨123, true, (306319/1000000)⟩, ⟨236, true, (120319/1000000)⟩, ⟨146, false, (583441/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨469, false, (310089/500000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨128, false, (202900968121/250000000000)⟩, ⟨259, false, (84819/125000)⟩, ⟨258, false, (817327268147/1000000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (292870372543/500000000000)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (164467319049/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 26, 28, 29, 34, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [62, 14, 51], ⟨358, true, (82887/250000)⟩⟩, ⟨.polynomial 50, [57, 56, 12], ⟨146, true, (414087/1000000)⟩⟩, ⟨.polynomial 51, [7, 52], ⟨248, true, (148291/1000000)⟩⟩, ⟨.polynomial 73, [28, 39], ⟨356, true, (8443/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [53, 71, 22, 82, 25, 26, 66], ⟨367, true, (74089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 66, 22, 82, 79, 4, 58], ⟨568, true, (96877/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 4, 72, 30, 26, 63, 58], ⟨569, true, (266811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 63, 8, 30, 27, 64, 59], ⟨579, true, (33009/250000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (33009/250000)⟩, ⟨569, true, (266811/1000000)⟩, ⟨568, true, (96877/250000)⟩, ⟨367, true, (74089/500000)⟩, ⟨356, true, (8443/40000)⟩, ⟨248, true, (148291/1000000)⟩, ⟨146, true, (414087/1000000)⟩, ⟨358, true, (82887/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [50, 20, 74, 75, 24, 8, 72], ⟨346, true, (198701/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [49, 2, 74, 76, 12, 77], ⟨246, true, (9109/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [48, 69, 72, 17, 20, 29, 3], ⟨679, true, (206031/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [47, 62, 25, 73, 26, 56], ⟨78, false, (244971/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [47, 45, 67, 71, 9, 14, 25], ⟨278, true, (40113/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [41, 24, 68, 69, 82, 3], ⟨247, true, (66927/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [46, 3, 68, 69, 30, 41, 18], ⟨237, true, (156493/1000000)⟩⟩, ⟨.polynomial 56, [92, 91, 6], ⟨34, true, (384701/1000000)⟩⟩]
def state58 : List Endpoint := [⟨34, true, (384701/1000000)⟩, ⟨237, true, (156493/1000000)⟩, ⟨247, true, (66927/500000)⟩, ⟨278, true, (40113/200000)⟩, ⟨78, false, (244971/500000)⟩, ⟨679, true, (206031/1000000)⟩, ⟨246, true, (9109/62500)⟩, ⟨346, true, (198701/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 74, [93, 88, 11], ⟨37, true, (167089/500000)⟩⟩, ⟨.polynomial 61, [3, 25, 76], ⟨245, true, (369391/1000000)⟩⟩, ⟨.polynomial 75, [26, 5, 69], ⟨258, true, (218051/500000)⟩⟩, ⟨.polynomial 62, [86, 84, 12], ⟨259, true, (452811/1000000)⟩⟩, ⟨.polynomial 65, [54, 91, 94, 92, 8], ⟨56, true, (1783/10000)⟩⟩, ⟨.polynomial 3, [47, 18, 91, 90, 60], ⟨234, true, (33873/250000)⟩⟩, ⟨.polynomial 14, [31, 21, 96, 92, 63], ⟨38, true, (17827/125000)⟩⟩, ⟨.polynomial 16, [85, 28, 74, 7, 22, 98, 69], ⟨378, true, (4549/31250)⟩⟩]
def state59 : List Endpoint := [⟨378, true, (4549/31250)⟩, ⟨38, true, (17827/125000)⟩, ⟨234, true, (33873/250000)⟩, ⟨56, true, (1783/10000)⟩, ⟨259, true, (452811/1000000)⟩, ⟨258, true, (218051/500000)⟩, ⟨245, true, (369391/1000000)⟩, ⟨37, true, (167089/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨378, true, (4549/31250)⟩, ⟨38, true, (17827/125000)⟩, ⟨234, true, (33873/250000)⟩, ⟨56, true, (1783/10000)⟩, ⟨259, true, (452811/1000000)⟩, ⟨258, true, (218051/500000)⟩, ⟨245, true, (369391/1000000)⟩, ⟨37, true, (167089/500000)⟩, ⟨34, true, (384701/1000000)⟩, ⟨237, true, (156493/1000000)⟩, ⟨247, true, (66927/500000)⟩, ⟨278, true, (40113/200000)⟩, ⟨246, true, (9109/62500)⟩, ⟨579, true, (33009/250000)⟩, ⟨568, true, (96877/250000)⟩, ⟨356, true, (8443/40000)⟩, ⟨146, true, (414087/1000000)⟩, ⟨358, true, (82887/250000)⟩, ⟨239, true, (65593/200000)⟩, ⟨48, true, (90943/250000)⟩, ⟨14, true, (30863/62500)⟩, ⟨123, true, (306319/1000000)⟩, ⟨236, true, (120319/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨456, true, (31561/100000)⟩, ⟨567, true, (12961/100000)⟩, ⟨57, true, (61331/250000)⟩, ⟨456, false, (264765231269/500000000000)⟩, ⟨358, false, (232878826127/500000000000)⟩, ⟨349, false, (31686679879/40000000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨125, false, (189871214561/250000000000)⟩, ⟨249, false, (871931/1000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (806621/1000000)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨24, false, (302987182741/500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (41666396409/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨134, true, (488079104001/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 20, 22, 23, 28, 29, 30, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 23, [63, 5, 58, 6, 19, 54, 38], ⟨468, true, (177807/1000000)⟩⟩, ⟨.polynomial 24, [18, 66, 62, 23, 2, 55, 38], ⟨268, true, (158189/1000000)⟩⟩, ⟨.polynomial 69, [49, 54, 18, 6, 27, 26, 35], ⟨156, true, (135027/500000)⟩⟩, ⟨.polynomial 27, [19, 52, 45, 53, 46, 18, 34], ⟨167, true, (114047/500000)⟩⟩, ⟨.polynomial 71, [6, 17, 59, 53, 22, 50, 34], ⟨257, true, (142561/1000000)⟩⟩, ⟨.polynomial 76, [13, 45, 67, 22, 12, 50, 40], ⟨347, true, (56593/500000)⟩⟩, ⟨.polynomial 40, [69, 64, 5], ⟨48, true, (363807/1000000)⟩⟩, ⟨.polynomial 44, [17, 2, 53], ⟨245, true, (73883/200000)⟩⟩]
def state60 : List Endpoint := [⟨245, true, (73883/200000)⟩, ⟨48, true, (363807/1000000)⟩, ⟨347, true, (56593/500000)⟩, ⟨257, true, (142561/1000000)⟩, ⟨167, true, (114047/500000)⟩, ⟨156, true, (135027/500000)⟩, ⟨268, true, (158189/1000000)⟩, ⟨468, true, (177807/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 46, [3, 19, 48], ⟨258, true, (218063/500000)⟩⟩, ⟨.polynomial 48, [3, 58, 55], ⟨345, true, (149593/500000)⟩⟩, ⟨.polynomial 49, [59, 10, 50], ⟨358, true, (20723/62500)⟩⟩, ⟨.polynomial 50, [54, 53, 7], ⟨146, true, (207047/500000)⟩⟩, ⟨.polynomial 51, [5, 51], ⟨248, true, (29661/200000)⟩⟩, ⟨.polynomial 73, [27, 42], ⟨356, true, (211081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [52, 68, 17, 79, 21, 23, 63], ⟨367, true, (74093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 3, 68, 27, 19, 59, 56], ⟨569, true, (26709/100000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (26709/100000)⟩, ⟨367, true, (74093/500000)⟩, ⟨356, true, (211081/1000000)⟩, ⟨248, true, (29661/200000)⟩, ⟨146, true, (207047/500000)⟩, ⟨358, true, (20723/62500)⟩, ⟨345, true, (149593/500000)⟩, ⟨258, true, (218063/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [48, 13, 69, 70, 18, 6, 67], ⟨346, true, (198711/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [46, 57, 17, 66, 18, 52], ⟨78, false, (97987/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [46, 44, 60, 64, 5, 9, 16], ⟨278, true, (20059/100000)⟩⟩, ⟨.polynomial 56, [83, 82, 2], ⟨34, true, (384711/1000000)⟩⟩, ⟨.polynomial 74, [84, 79, 5], ⟨37, true, (167093/500000)⟩⟩, ⟨.polynomial 75, [16, 2, 61], ⟨258, true, (436151/1000000)⟩⟩, ⟨.polynomial 62, [76, 74, 6], ⟨259, true, (45309/100000)⟩⟩, ⟨.polynomial 65, [50, 81, 84, 82, 5], ⟨56, true, (178303/1000000)⟩⟩]
def state62 : List Endpoint := [⟨56, true, (178303/1000000)⟩, ⟨259, true, (45309/100000)⟩, ⟨258, true, (436151/1000000)⟩, ⟨37, true, (167093/500000)⟩, ⟨34, true, (384711/1000000)⟩, ⟨278, true, (20059/100000)⟩, ⟨78, false, (97987/200000)⟩, ⟨346, true, (198711/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨56, true, (178303/1000000)⟩, ⟨259, true, (45309/100000)⟩, ⟨258, true, (436151/1000000)⟩, ⟨37, true, (167093/500000)⟩, ⟨34, true, (384711/1000000)⟩, ⟨346, true, (198711/1000000)⟩, ⟨356, true, (211081/1000000)⟩, ⟨146, true, (207047/500000)⟩, ⟨358, true, (20723/62500)⟩, ⟨245, true, (73883/200000)⟩, ⟨48, true, (363807/1000000)⟩, ⟨14, true, (30863/62500)⟩, ⟨123, true, (306319/1000000)⟩, ⟨236, true, (120319/1000000)⟩, ⟨149, true, (21843/200000)⟩, ⟨129, true, (102867/1000000)⟩, ⟨345, false, (235239641293/500000000000)⟩, ⟨124, false, (427925984061/500000000000)⟩, ⟨58, false, (863083/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (152892011609/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (264374553861/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 7, 10, 12, 13, 16, 17, 44, 45, 46, 47, 48, 55, 58, 59, 60, 62, 64, 65, 66, 67, 69, 70, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 16, [28, 10, 21, 4, 8, 38, 19], ⟨378, true, (18197/125000)⟩⟩, ⟨.polynomial 23, [40, 3, 36, 10, 11, 32, 21], ⟨468, true, (5557/31250)⟩⟩, ⟨.polynomial 27, [9, 30, 25, 31, 26, 8, 18], ⟨167, true, (228097/1000000)⟩⟩, ⟨.polynomial 80, [17, 16, 18, 8, 35, 30, 20], ⟨369, true, (2293/20000)⟩⟩, ⟨.polynomial 76, [8, 25, 42, 12, 7, 29, 22], ⟨347, true, (113191/1000000)⟩⟩, ⟨.polynomial 35, [45, 5, 36], ⟨25, true, (364303/1000000)⟩⟩, ⟨.polynomial 40, [45, 41, 4], ⟨48, true, (22739/62500)⟩⟩, ⟨.polynomial 43, [20, 37, 3], ⟨239, true, (327969/1000000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (327969/1000000)⟩, ⟨48, true, (22739/62500)⟩, ⟨25, true, (364303/1000000)⟩, ⟨347, true, (113191/1000000)⟩, ⟨369, true, (2293/20000)⟩, ⟨167, true, (228097/1000000)⟩, ⟨468, true, (5557/31250)⟩, ⟨378, true, (18197/125000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 48, [3, 36, 34], ⟨345, true, (299191/1000000)⟩⟩, ⟨.polynomial 49, [37, 8, 30], ⟨358, true, (41447/125000)⟩⟩, ⟨.polynomial 50, [34, 33, 7], ⟨146, true, (414097/1000000)⟩⟩, ⟨.polynomial 81, [2], ⟨135, false, (700809/1000000)⟩⟩]
def state64 : List Endpoint := [⟨135, false, (700809/1000000)⟩, ⟨146, true, (414097/1000000)⟩, ⟨358, true, (41447/125000)⟩, ⟨345, true, (299191/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-22739/62500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-30863/62500),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-306319/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-45309/100000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-41447/125000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((700809/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-414097/1000000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6]), (-1,[1])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-364303/1000000),[])]
def factor31 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-327969/1000000),[])]
def factor32 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor33 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨48, true, (22739/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((22739/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (30863/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((30863/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (306319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((306319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (45309/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((45309/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (41447/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((41447/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (700809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((700809/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (414097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((414097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.order.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨25, true, (364303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((364303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (327969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((327969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((1077/6250),(173313/500000)), ((171361/1000000),(17623/50000)), ((59033/100000),(711053/1000000)), ((65827/125000),(711053/1000000)), ((59033/100000),(711053/1000000)), ((136303/200000),(837927/1000000)), ((62693/250000),(390523/1000000)), ((51517/200000),(197361/500000)), ((681859/1000000),(389311/500000)), ((132621/250000),(663521/1000000)), ((229827/250000),1), ((1077/6250),(353113/1000000)), ((69861/500000),(263847/1000000)), ((872199/1000000),1)]

def box0 : Box := [((4283/31250),(14771/40000)), ((64047/500000),(462353/1000000)), ((8446/15625),(806621/1000000)), ((500741/1000000),(806621/1000000)), ((263439/500000),(806621/1000000)), ((39429/62500),(863083/1000000)), ((110189/500000),(49553/100000)), ((228221/1000000),(509143/1000000)), ((622937/1000000),(826883/1000000)), ((231343/500000),(185249/250000)), ((427809/500000),1), ((137061/1000000),(442797/1000000)), ((64047/500000),(103891/250000)), ((782993/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(4283/31250)⟩, ⟨1,1,true,(64047/500000)⟩, ⟨2,3,true,(500741/1000000)⟩, ⟨2,11,false,(442797/1000000)⟩, ⟨3,0,false,(14771/40000)⟩, ⟨3,5,true,(39429/62500)⟩, ⟨4,12,true,(64047/500000)⟩, ⟨5,11,true,(137061/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4283/31250),(14771/40000)), ((64047/500000),(451709/1000000)), ((8446/15625),(92219/125000)), ((500741/1000000),(806621/1000000)), ((9081/15625),(158917/200000)), ((39429/62500),(53779/62500)), ((110189/500000),(49553/100000)), ((228221/1000000),(509143/1000000)), ((622937/1000000),(826883/1000000)), ((231343/500000),(185249/250000)), ((87769/100000),1), ((137061/1000000),(442797/1000000)), ((64047/500000),(353531/1000000)), ((789663/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(451709/1000000)⟩, ⟨7,13,true,(789663/1000000)⟩, ⟨8,4,true,(9081/15625)⟩, ⟨8,12,false,(353531/1000000)⟩, ⟨9,2,false,(92219/125000)⟩, ⟨9,10,true,(87769/100000)⟩, ⟨10,4,false,(158917/200000)⟩, ⟨11,5,false,(53779/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4283/31250),(14771/40000)), ((64047/500000),(451709/1000000)), ((8446/15625),(92219/125000)), ((500741/1000000),(806621/1000000)), ((9081/15625),(158917/200000)), ((39429/62500),(53779/62500)), ((110547/500000),(433997/1000000)), ((230057/1000000),(233041/500000)), ((622937/1000000),(826883/1000000)), ((241751/500000),(183481/250000)), ((87769/100000),1), ((137061/1000000),(442797/1000000)), ((64047/500000),(353531/1000000)), ((403707/500000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(403707/500000)⟩, ⟨12,6,false,(433997/1000000)⟩, ⟨12,7,false,(119343/250000)⟩, ⟨13,9,true,(241751/500000)⟩, ⟨14,9,false,(183481/250000)⟩, ⟨15,7,false,(233041/500000)⟩, ⟨16,7,true,(230057/1000000)⟩, ⟨17,6,true,(110547/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4767/31250),(14771/40000)), ((64047/500000),(451709/1000000)), ((9081/15625),(92219/125000)), ((500741/1000000),(806621/1000000)), ((9081/15625),(92219/125000)), ((39429/62500),(26483/31250)), ((110547/500000),(433997/1000000)), ((230057/1000000),(434463/1000000)), ((653193/1000000),(818089/1000000)), ((241751/500000),(183481/250000)), ((87769/100000),1), ((4767/31250),(442797/1000000)), ((64047/500000),(353531/1000000)), ((403707/500000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(653193/1000000)⟩, ⟨19,8,false,(818089/1000000)⟩, ⟨20,7,false,(434463/1000000)⟩, ⟨21,2,true,(9081/15625)⟩, ⟨21,4,false,(92219/125000)⟩, ⟨22,0,true,(4767/31250)⟩, ⟨23,11,true,(4767/31250)⟩, ⟨24,5,false,(26483/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((153993/1000000),(14771/40000)), ((145657/1000000),(433997/1000000)), ((9081/15625),(92219/125000)), ((32273/62500),(92219/125000)), ((9081/15625),(92219/125000)), ((636277/1000000),(26483/31250)), ((110547/500000),(433997/1000000)), ((230057/1000000),(434463/1000000)), ((653193/1000000),(818089/1000000)), ((241751/500000),(183481/250000)), ((87769/100000),1), ((4767/31250),(442797/1000000)), ((133829/1000000),(353531/1000000)), ((403707/500000),1)]
def cutGroup4 : List Cut := [⟨25,12,true,(133829/1000000)⟩, ⟨26,1,true,(133829/1000000)⟩, ⟨27,1,false,(433997/1000000)⟩, ⟨28,3,false,(92219/125000)⟩, ⟨29,5,true,(636277/1000000)⟩, ⟨0,0,true,(153993/1000000)⟩, ⟨30,1,true,(145657/1000000)⟩, ⟨2,3,true,(32273/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((153993/1000000),(22103/62500)), ((145657/1000000),(75259/200000)), ((9081/15625),(92219/125000)), ((32273/62500),(92219/125000)), ((9081/15625),(92219/125000)), ((667603/1000000),(26483/31250)), ((110547/500000),(433997/1000000)), ((230057/1000000),(434463/1000000)), ((653193/1000000),(818089/1000000)), ((241751/500000),(183481/250000)), ((87769/100000),1), ((157069/1000000),(46741/125000)), ((134109/1000000),(353531/1000000)), ((403707/500000),1)]
def cutGroup5 : List Cut := [⟨2,11,false,(46741/125000)⟩, ⟨3,0,false,(22103/62500)⟩, ⟨3,5,true,(647801/1000000)⟩, ⟨4,12,true,(134109/1000000)⟩, ⟨5,11,true,(157069/1000000)⟩, ⟨31,1,false,(409783/1000000)⟩, ⟨6,1,false,(75259/200000)⟩, ⟨32,5,true,(667603/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((153993/1000000),(22103/62500)), ((145657/1000000),(75259/200000)), ((9081/15625),(716937/1000000)), ((32273/62500),(92219/125000)), ((587199/1000000),(92219/125000)), ((667603/1000000),(52871/62500)), ((110547/500000),(16481/40000)), ((230057/1000000),(434463/1000000)), ((653193/1000000),(818089/1000000)), ((252831/500000),(183481/250000)), ((114213/125000),1), ((157069/1000000),(46741/125000)), ((134109/1000000),(142331/500000)), ((213521/250000),1)]
def cutGroup6 : List Cut := [⟨8,4,true,(587199/1000000)⟩, ⟨8,12,false,(142331/500000)⟩, ⟨9,2,false,(716937/1000000)⟩, ⟨9,10,true,(114213/125000)⟩, ⟨11,5,false,(52871/62500)⟩, ⟨11,13,true,(213521/250000)⟩, ⟨12,6,false,(16481/40000)⟩, ⟨13,9,true,(252831/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((153993/1000000),(22103/62500)), ((145657/1000000),(75259/200000)), ((587199/1000000),(716937/1000000)), ((32273/62500),(92219/125000)), ((587199/1000000),(92219/125000)), ((667603/1000000),(52871/62500)), ((233819/1000000),(16481/40000)), ((247673/1000000),(25409/62500)), ((27089/40000),(31851/40000)), ((252831/500000),(682271/1000000)), ((114213/125000),1), ((157069/1000000),(46741/125000)), ((134109/1000000),(142331/500000)), ((213521/250000),1)]
def cutGroup7 : List Cut := [⟨14,9,false,(682271/1000000)⟩, ⟨15,7,false,(418909/1000000)⟩, ⟨16,7,true,(247673/1000000)⟩, ⟨17,6,true,(233819/1000000)⟩, ⟨18,8,true,(27089/40000)⟩, ⟨19,8,false,(31851/40000)⟩, ⟨20,7,false,(25409/62500)⟩, ⟨21,2,true,(587199/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((20349/125000),(22103/62500)), ((171361/1000000),(75259/200000)), ((587199/1000000),(716937/1000000)), ((65827/125000),(716937/1000000)), ((587199/1000000),(716937/1000000)), ((667603/1000000),(420217/500000)), ((233819/1000000),(16481/40000)), ((247673/1000000),(25409/62500)), ((27089/40000),(31851/40000)), ((252831/500000),(682271/1000000)), ((114213/125000),1), ((20349/125000),(46741/125000)), ((3431/25000),(142331/500000)), ((213521/250000),1)]
def cutGroup8 : List Cut := [⟨21,4,false,(716937/1000000)⟩, ⟨22,0,true,(20349/125000)⟩, ⟨23,11,true,(20349/125000)⟩, ⟨24,5,false,(420217/500000)⟩, ⟨25,12,true,(3431/25000)⟩, ⟨28,3,false,(716937/1000000)⟩, ⟨30,1,true,(171361/1000000)⟩, ⟨2,3,true,(65827/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((20349/125000),(173313/500000)), ((171361/1000000),(17623/50000)), ((587199/1000000),(711053/1000000)), ((65827/125000),(716937/1000000)), ((59033/100000),(716937/1000000)), ((136303/200000),(420217/500000)), ((233819/1000000),(16481/40000)), ((247673/1000000),(25409/62500)), ((27089/40000),(31851/40000)), ((252831/500000),(682271/1000000)), ((114213/125000),1), ((85231/500000),(353113/1000000)), ((3431/25000),(263847/1000000)), ((213521/250000),1)]
def cutGroup9 : List Cut := [⟨2,11,false,(353113/1000000)⟩, ⟨3,0,false,(173313/500000)⟩, ⟨5,11,true,(85231/500000)⟩, ⟨6,1,false,(17623/50000)⟩, ⟨32,5,true,(136303/200000)⟩, ⟨8,4,true,(59033/100000)⟩, ⟨8,12,false,(263847/1000000)⟩, ⟨9,2,false,(711053/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((20349/125000),(173313/500000)), ((171361/1000000),(17623/50000)), ((587199/1000000),(711053/1000000)), ((65827/125000),(716937/1000000)), ((59033/100000),(716937/1000000)), ((136303/200000),(209893/250000)), ((233819/1000000),(390523/1000000)), ((247673/1000000),(398241/1000000)), ((27089/40000),(31851/40000)), ((132621/250000),(663521/1000000)), ((229827/250000),1), ((85231/500000),(353113/1000000)), ((3431/25000),(263847/1000000)), ((872199/1000000),1)]
def cutGroup10 : List Cut := [⟨9,10,true,(229827/250000)⟩, ⟨11,5,false,(209893/250000)⟩, ⟨11,13,true,(872199/1000000)⟩, ⟨12,6,false,(390523/1000000)⟩, ⟨33,7,false,(100713/250000)⟩, ⟨13,9,true,(132621/250000)⟩, ⟨14,9,false,(663521/1000000)⟩, ⟨15,7,false,(398241/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((1077/6250),(173313/500000)), ((171361/1000000),(17623/50000)), ((59033/100000),(711053/1000000)), ((65827/125000),(716937/1000000)), ((59033/100000),(711053/1000000)), ((136303/200000),(209893/250000)), ((62693/250000),(390523/1000000)), ((51517/200000),(197361/500000)), ((681859/1000000),(389311/500000)), ((132621/250000),(663521/1000000)), ((229827/250000),1), ((85231/500000),(353113/1000000)), ((3431/25000),(263847/1000000)), ((872199/1000000),1)]
def cutGroup11 : List Cut := [⟨16,7,true,(51517/200000)⟩, ⟨17,6,true,(62693/250000)⟩, ⟨18,8,true,(681859/1000000)⟩, ⟨19,8,false,(389311/500000)⟩, ⟨20,7,false,(197361/500000)⟩, ⟨21,2,true,(59033/100000)⟩, ⟨21,4,false,(711053/1000000)⟩, ⟨22,0,true,(1077/6250)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨23,11,true,(1077/6250)⟩, ⟨24,5,false,(837927/1000000)⟩, ⟨25,12,true,(69861/500000)⟩, ⟨28,3,false,(711053/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-328932897/1000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-58414978047/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3279424187/20000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-137377442571/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-91465014047/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3291718001/8000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-115270976689/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-75110226063/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-334309257093/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-199807/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((3593425383/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-26005203463/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-226301377823/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-307719053873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((5158985777/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-328375696693/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-64798740259/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-11565894613/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-196704031443/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((9403635413/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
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

def seeds : List Endpoint := [⟨168, false, (57345527949/125000000000)⟩, ⟨589, false, (509806957627/1000000000000)⟩, ⟨578, false, (39957132393/250000000000)⟩, ⟨478, false, (171393055353/1000000000000)⟩, ⟨148, false, (68621339601/125000000000)⟩, ⟨146, false, (68565694159/125000000000)⟩, ⟨457, false, (165899589757/1000000000000)⟩, ⟨138, false, (27586337569/50000000000)⟩, ⟨359, false, (571331/1000000)⟩, ⟨358, false, (40967/100000)⟩, ⟨347, false, (111812006103/500000000000)⟩, ⟨134, false, (38151473579/50000000000)⟩, ⟨345, false, (40967/100000)⟩, ⟨128, false, (377424394073/500000000000)⟩, ⟨259, false, (571331/1000000)⟩, ⟨125, false, (652934756711/1000000000000)⟩, ⟨249, false, (851136005867/1000000000000)⟩, ⟨124, false, (408092872243/500000000000)⟩, ⟨18, false, (665607/1000000)⟩, ⟨58, false, (5173/6250)⟩, ⟨15, false, (473281854171/1000000000000)⟩, ⟨48, false, (538733/1000000)⟩, ⟨14, false, (665607/1000000)⟩, ⟨45, false, (7731605529/12500000000)⟩, ⟨37, false, (495219769807/1000000000000)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨35, false, (711053/1000000)⟩, ⟨34, false, (605752911631/1000000000000)⟩, ⟨27, false, (23848965067/62500000000)⟩, ⟨25, false, (238378828609/500000000000)⟩, ⟨24, false, (23753597021/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (109854673357/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (54399406763/125000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (94336283401/1000000000000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (11848526421/50000000000)⟩, ⟨389, true, (51740468133/200000000000)⟩, ⟨138, true, (52891511857/200000000000)⟩, ⟨137, true, (176369899407/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (326483/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (59033/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (105373205031/500000000000)⟩, ⟨134, true, (571373601353/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (61474860243/500000000000)⟩, ⟨258, true, (440224149991/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (91378931607/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (392561371571/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (137377442571/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (228347078651/1000000000000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (215091112467/1000000000000)⟩, ⟨15, true, (19769502337/100000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (247523679/1562500000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (59033/100000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) true (57345527949/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((57345527949/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (509806957627/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((509806957627/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,8) true (39957132393/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((39957132393/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (171393055353/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((171393055353/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (68621339601/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((68621339601/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (68565694159/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((68565694159/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (165899589757/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((165899589757/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (27586337569/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((27586337569/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (571331/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((571331/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (40967/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((40967/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (111812006103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((111812006103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (38151473579/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((38151473579/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (40967/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((40967/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (377424394073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((377424394073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (571331/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((571331/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (652934756711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((652934756711/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (851136005867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((851136005867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (408092872243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((408092872243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (665607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((665607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (5173/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((5173/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (473281854171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((473281854171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (538733/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((538733/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (665607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((665607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (7731605529/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((7731605529/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (495219769807/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((495219769807/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (473281854171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((473281854171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (711053/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((711053/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (605752911631/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((605752911631/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (23848965067/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((23848965067/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (238378828609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((238378828609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (23753597021/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((23753597021/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (109854673357/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-109854673357/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (54399406763/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-54399406763/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,9) true (94336283401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 false
              [(-1,[4, 13]), (1,[3, 4]), (1,[13]), (1,[12]), (-1,[]), (-1,[3, 12])] ((-94336283401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (11848526421/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-11848526421/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,8,9) true (51740468133/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 false
              [(-1,[10, 13]), (1,[2, 13]), (1,[11, 12]), (-1,[2, 11])] ((-51740468133/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (52891511857/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-52891511857/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,7) false (176369899407/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-176369899407/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (326483/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-326483/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (59033/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-59033/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (105373205031/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-105373205031/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (571373601353/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-571373601353/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (61474860243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-61474860243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (440224149991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-440224149991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (91378931607/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-91378931607/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (392561371571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-392561371571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,9) true (137377442571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
              [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-137377442571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (228347078651/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-228347078651/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,7) false (215091112467/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
              [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-215091112467/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,1) true (19769502337/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-19769502337/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (247523679/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-247523679/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (59033/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-59033/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(-1,[14, 68]), (-1,[46, 18]), (1,[48, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(-1,[235, 578]), (1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(-1,[357, 589]), (1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 6 2 5 7 8
def clause : Clause := [[(-1,[257, 68]), (-1,[578, 26]), (1,[278, 56]), (-1,[258, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [[(-1,[125, 67]), (1,[156, 27]), (-1,[126, 57]), (-1,[256, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 3 4 5 7
def clause : Clause := [[(1,[345, 267]), (-1,[457, 236]), (-1,[357, 246]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 8 2 5 6 9
def clause : Clause := [[(-1,[256, 389]), (-1,[569, 238]), (-1,[269, 358]), (1,[259, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(-1,[136, 478]), (1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 0 3 1 6
def clause : Clause := [[(1,[13, 567]), (-1,[136, 57]), (-1,[16, 357]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 6 2 3 7 8
def clause : Clause := [[(1,[237, 168]), (-1,[378, 126]), (-1,[278, 136]), (-1,[238, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (1,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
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
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(1,[25, 356]), (-1,[35, 256]), (-1,[56, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,2,6,8⟩
def clause : Clause := [[(1,[25, 568]), (-1,[56, 258]), (-1,[58, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (-1,[357, 568]), (1,[358, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [[(1,[26, 356]), (-1,[36, 256]), (-1,[56, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(-1,[26, 368]), (1,[36, 268]), (-1,[68, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(-1,[67, 258]), (1,[678, 25]), (-1,[78, 256]), (-1,[68, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 8 3 5 1 7
def clause : Clause := [[(-1,[135, 278]), (-1,[157, 238]), (1,[137, 258]), (-1,[357, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [30, 80, 75], ⟨246, false, (18067/62500)⟩⟩, ⟨.polynomial 1, [30, 81, 59], ⟨56, false, (145379/500000)⟩⟩, ⟨.polynomial 2, [79, 77, 55], ⟨34, true, (198373/500000)⟩⟩, ⟨.polynomial 3, [77, 75, 45], ⟨45, true, (401091/1000000)⟩⟩, ⟨.polynomial 4, [78, 74, 44], ⟨14, true, (414347/1000000)⟩⟩, ⟨.polynomial 4, [27, 79, 45], ⟨17, false, (479607/1000000)⟩⟩, ⟨.polynomial 5, [80, 72, 43], ⟨49, true, (230377/500000)⟩⟩, ⟨.polynomial 6, [16, 57, 41], ⟨378, false, (22367/100000)⟩⟩]
def state0 : List Endpoint := [⟨378, false, (22367/100000)⟩, ⟨49, true, (230377/500000)⟩, ⟨17, false, (479607/1000000)⟩, ⟨14, true, (414347/1000000)⟩, ⟨45, true, (401091/1000000)⟩, ⟨34, true, (198373/500000)⟩, ⟨56, false, (145379/500000)⟩, ⟨246, false, (18067/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [42, 41, 39], ⟨589, true, (147927/500000)⟩⟩, ⟨.polynomial 8, [6, 76, 85, 84, 30], ⟨36, true, (19167/200000)⟩⟩, ⟨.polynomial 9, [88, 81, 86, 83, 36], ⟨18, true, (316353/1000000)⟩⟩, ⟨.polynomial 10, [7, 78, 86, 82, 9], ⟨48, true, (87567/250000)⟩⟩, ⟨.polynomial 11, [7, 79, 87, 1, 33], ⟨16, true, (63069/500000)⟩⟩, ⟨.polynomial 12, [85, 80, 84, 81, 11], ⟨78, true, (36347/125000)⟩⟩, ⟨.polynomial 13, [76, 69, 74, 72, 28], ⟨246, true, (44217/250000)⟩⟩, ⟨.polynomial 13, [77, 70, 75, 73, 14], ⟨259, true, (349567/1000000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (349567/1000000)⟩, ⟨246, true, (44217/250000)⟩, ⟨78, true, (36347/125000)⟩, ⟨16, true, (63069/500000)⟩, ⟨48, true, (87567/250000)⟩, ⟨18, true, (316353/1000000)⟩, ⟨36, true, (19167/200000)⟩, ⟨589, true, (147927/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [77, 71, 1, 72, 32], ⟨126, true, (101379/1000000)⟩⟩, ⟨.polynomial 15, [82, 69, 80, 71, 24], ⟨234, true, (7167/50000)⟩⟩, ⟨.polynomial 16, [83, 67, 81, 69, 25], ⟨235, true, (240593/1000000)⟩⟩, ⟨.polynomial 17, [16, 59, 93, 73, 41], ⟨347, true, (135267/1000000)⟩⟩, ⟨.polynomial 18, [81, 59, 5, 60, 25], ⟨247, true, (147651/1000000)⟩⟩, ⟨.polynomial 19, [75, 60, 74, 61, 31], ⟨146, true, (65053/200000)⟩⟩, ⟨.polynomial 20, [101, 56, 93, 72, 31], ⟨57, true, (145779/500000)⟩⟩, ⟨.polynomial 21, [4, 57, 80, 73, 32], ⟨257, true, (154553/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (154553/1000000)⟩, ⟨57, true, (145779/500000)⟩, ⟨146, true, (65053/200000)⟩, ⟨247, true, (147651/1000000)⟩, ⟨347, true, (135267/1000000)⟩, ⟨235, true, (240593/1000000)⟩, ⟨234, true, (7167/50000)⟩, ⟨126, true, (101379/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [75, 58, 74, 60, 33], ⟨157, true, (116403/500000)⟩⟩, ⟨.polynomial 23, [75, 16, 73, 59, 34], ⟨579, true, (141277/1000000)⟩⟩, ⟨.polynomial 24, [104, 61, 95, 77, 46], ⟨139, true, (170823/1000000)⟩⟩, ⟨.polynomial 25, [88, 62, 83, 70, 42], ⟨149, true, (143471/1000000)⟩⟩, ⟨.polynomial 26, [102, 3, 5, 68, 34], ⟨17, true, (293947/1000000)⟩⟩, ⟨.polynomial 26, [103, 4, 6, 69, 23], ⟨457, true, (50839/500000)⟩⟩, ⟨.polynomial 27, [88, 23, 85, 26, 14, 105, 60], ⟨569, true, (47429/200000)⟩⟩, ⟨.polynomial 28, [81, 19, 65, 28, 80, 105, 54], ⟨378, true, (38567/250000)⟩⟩]
def state3 : List Endpoint := [⟨378, true, (38567/250000)⟩, ⟨569, true, (47429/200000)⟩, ⟨457, true, (50839/500000)⟩, ⟨17, true, (293947/1000000)⟩, ⟨149, true, (143471/1000000)⟩, ⟨139, true, (170823/1000000)⟩, ⟨579, true, (141277/1000000)⟩, ⟨157, true, (116403/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [8, 99, 66, 112, 89, 100, 30], ⟨278, true, (54997/250000)⟩⟩, ⟨.polynomial 30, [83, 100, 67, 23, 82, 101, 25], ⟨56, true, (194521/1000000)⟩⟩, ⟨.polynomial 31, [93, 102, 17, 11, 92, 5, 62], ⟨156, true, (260457/1000000)⟩⟩, ⟨.polynomial 32, [86, 102, 0, 111, 82, 106, 53], ⟨356, true, (120719/500000)⟩⟩, ⟨.polynomial 33, [83, 96, 68, 18, 9, 21, 53], ⟨369, true, (132427/1000000)⟩⟩, ⟨.polynomial 34, [7, 101, 87, 22, 17, 95, 49], ⟨267, true, (4697/50000)⟩⟩, ⟨.polynomial 35, [33, 88, 78, 117, 112, 89, 50], ⟨17, true, (72417/200000)⟩⟩, ⟨.polynomial 36, [17, 89, 78, 90, 79, 3, 51], ⟨167, true, (13133/50000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (13133/50000)⟩, ⟨17, true, (72417/200000)⟩, ⟨267, true, (4697/50000)⟩, ⟨369, true, (132427/1000000)⟩, ⟨356, true, (120719/500000)⟩, ⟨156, true, (260457/1000000)⟩, ⟨56, true, (194521/1000000)⟩, ⟨278, true, (54997/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (13133/50000)⟩, ⟨17, true, (72417/200000)⟩, ⟨267, true, (4697/50000)⟩, ⟨369, true, (132427/1000000)⟩, ⟨356, true, (120719/500000)⟩, ⟨56, true, (194521/1000000)⟩, ⟨278, true, (54997/250000)⟩, ⟨378, true, (38567/250000)⟩, ⟨569, true, (47429/200000)⟩, ⟨457, true, (50839/500000)⟩, ⟨149, true, (143471/1000000)⟩, ⟨139, true, (170823/1000000)⟩, ⟨579, true, (141277/1000000)⟩, ⟨157, true, (116403/500000)⟩, ⟨57, true, (145779/500000)⟩, ⟨247, true, (147651/1000000)⟩, ⟨347, true, (135267/1000000)⟩, ⟨234, true, (7167/50000)⟩, ⟨126, true, (101379/1000000)⟩, ⟨246, true, (44217/250000)⟩, ⟨78, true, (36347/125000)⟩, ⟨16, true, (63069/500000)⟩, ⟨48, true, (87567/250000)⟩, ⟨36, true, (19167/200000)⟩, ⟨168, false, (57345527949/125000000000)⟩, ⟨589, false, (509806957627/1000000000000)⟩, ⟨578, false, (39957132393/250000000000)⟩, ⟨478, false, (171393055353/1000000000000)⟩, ⟨148, false, (68621339601/125000000000)⟩, ⟨138, false, (27586337569/50000000000)⟩, ⟨359, false, (571331/1000000)⟩, ⟨358, false, (40967/100000)⟩, ⟨347, false, (111812006103/500000000000)⟩, ⟨134, false, (38151473579/50000000000)⟩, ⟨345, false, (40967/100000)⟩, ⟨128, false, (377424394073/500000000000)⟩, ⟨259, false, (571331/1000000)⟩, ⟨249, false, (851136005867/1000000000000)⟩, ⟨124, false, (408092872243/500000000000)⟩, ⟨18, false, (665607/1000000)⟩, ⟨58, false, (5173/6250)⟩, ⟨48, false, (538733/1000000)⟩, ⟨14, false, (665607/1000000)⟩, ⟨37, false, (495219769807/1000000000000)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨35, false, (711053/1000000)⟩, ⟨34, false, (605752911631/1000000000000)⟩, ⟨25, false, (238378828609/500000000000)⟩, ⟨24, false, (23753597021/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (94336283401/1000000000000)⟩, ⟨145, true, (11848526421/50000000000)⟩, ⟨389, true, (51740468133/200000000000)⟩, ⟨138, true, (52891511857/200000000000)⟩, ⟨137, true, (176369899407/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (59033/100000)⟩, ⟨346, true, (105373205031/500000000000)⟩, ⟨134, true, (571373601353/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (61474860243/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (247523679/1562500000)⟩, ⟨35, true, (59033/100000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 28, 30, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 71, 74, 75, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 98, 100, 101, 103, 104, 105, 107, 108, 109, 114, 115, 116, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [78, 58, 74, 65, 22, 60, 44], ⟨468, true, (58267/250000)⟩⟩, ⟨.polynomial 38, [76, 59, 21, 61, 75, 60, 45], ⟨678, true, (11151/62500)⟩⟩, ⟨.polynomial 39, [70, 59, 10, 73, 68, 63, 38], ⟨368, true, (126127/1000000)⟩⟩, ⟨.polynomial 40, [63, 55, 0, 57, 61, 56, 35], ⟨168, true, (201111/1000000)⟩⟩, ⟨.polynomial 41, [64, 18, 25, 66, 27, 17, 48], ⟨567, true, (64609/500000)⟩⟩, ⟨.polynomial 42, [22, 18, 75, 67, 78, 14, 38], ⟨257, true, (82749/500000)⟩⟩, ⟨.polynomial 43, [13, 24, 12, 66, 77, 6, 30], ⟨237, true, (32983/250000)⟩⟩, ⟨.polynomial 44, [24, 7, 72, 9, 80, 60, 45], ⟨367, true, (71841/500000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (71841/500000)⟩, ⟨237, true, (32983/250000)⟩, ⟨257, true, (82749/500000)⟩, ⟨567, true, (64609/500000)⟩, ⟨168, true, (201111/1000000)⟩, ⟨368, true, (126127/1000000)⟩, ⟨678, true, (11151/62500)⟩, ⟨468, true, (58267/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [71, 57, 59, 15, 19, 58, 38], ⟨178, true, (14901/100000)⟩⟩, ⟨.polynomial 46, [90, 87, 28], ⟨24, true, (90717/250000)⟩⟩, ⟨.polynomial 47, [91, 85, 12], ⟨27, true, (13997/50000)⟩⟩, ⟨.polynomial 48, [34, 89, 75], ⟨34, true, (399581/1000000)⟩⟩, ⟨.polynomial 49, [35, 33, 72], ⟨13, true, (314973/1000000)⟩⟩, ⟨.polynomial 50, [36, 88, 5], ⟨37, true, (332517/1000000)⟩⟩, ⟨.polynomial 51, [91, 28, 23], ⟨45, true, (121559/250000)⟩⟩, ⟨.polynomial 52, [92, 16, 69], ⟨14, true, (109617/200000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (109617/200000)⟩, ⟨45, true, (121559/250000)⟩, ⟨37, true, (332517/1000000)⟩, ⟨13, true, (314973/1000000)⟩, ⟨34, true, (399581/1000000)⟩, ⟨27, true, (13997/50000)⟩, ⟨24, true, (90717/250000)⟩, ⟨178, true, (14901/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [94, 90, 15], ⟨48, true, (104767/250000)⟩⟩, ⟨.polynomial 54, [94, 0, 44], ⟨78, true, (170337/500000)⟩⟩, ⟨.polynomial 55, [23, 58, 92], ⟨568, false, (540159/1000000)⟩⟩, ⟨.polynomial 56, [59, 1, 69], ⟨57, false, (197003/500000)⟩⟩, ⟨.polynomial 56, [34, 60, 70], ⟨78, false, (221561/500000)⟩⟩, ⟨.polynomial 56, [35, 3, 71], ⟨58, true, (45327/62500)⟩⟩, ⟨.polynomial 57, [43, 96, 18], ⟨18, true, (420249/1000000)⟩⟩, ⟨.polynomial 58, [98, 97, 21], ⟨78, true, (5694/15625)⟩⟩]
def state7 : List Endpoint := [⟨78, true, (5694/15625)⟩, ⟨18, true, (420249/1000000)⟩, ⟨58, true, (45327/62500)⟩, ⟨78, false, (221561/500000)⟩, ⟨57, false, (197003/500000)⟩, ⟨568, false, (540159/1000000)⟩, ⟨78, true, (170337/500000)⟩, ⟨48, true, (104767/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 59, [96, 42, 84], ⟨123, true, (287379/1000000)⟩⟩, ⟨.polynomial 60, [40, 19, 34], ⟨245, true, (414827/1000000)⟩⟩, ⟨.polynomial 61, [94, 92, 34], ⟨259, true, (84629/200000)⟩⟩, ⟨.polynomial 62, [43, 89, 36], ⟨345, true, (65989/200000)⟩⟩, ⟨.polynomial 63, [44, 87, 82], ⟨134, true, (290503/500000)⟩⟩, ⟨.polynomial 64, [91, 36, 79], ⟨358, true, (85067/250000)⟩⟩, ⟨.polynomial 65, [39, 83, 25], ⟨456, true, (40487/125000)⟩⟩, ⟨.polynomial 66, [85, 84, 31], ⟨146, true, (22433/50000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (22433/50000)⟩, ⟨456, true, (40487/125000)⟩, ⟨358, true, (85067/250000)⟩, ⟨134, true, (290503/500000)⟩, ⟨345, true, (65989/200000)⟩, ⟨259, true, (84629/200000)⟩, ⟨245, true, (414827/1000000)⟩, ⟨123, true, (287379/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 67, [45, 82, 23], ⟨158, true, (7419/15625)⟩⟩, ⟨.polynomial 68, [83, 45, 82], ⟨589, true, (327277/1000000)⟩⟩, ⟨.polynomial 69, [24, 75], ⟨28, true, (85887/500000)⟩⟩, ⟨.polynomial 70, [18, 83], ⟨248, true, (28057/125000)⟩⟩, ⟨.polynomial 71, [9, 83], ⟨59, true, (225943/1000000)⟩⟩, ⟨.polynomial 72, [38, 17], ⟨15, true, (55657/250000)⟩⟩, ⟨.polynomial 73, [8, 19], ⟨368, true, (160601/1000000)⟩⟩, ⟨.polynomial 74, [7, 67], ⟨168, true, (25987/125000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (25987/125000)⟩, ⟨368, true, (160601/1000000)⟩, ⟨15, true, (55657/250000)⟩, ⟨59, true, (225943/1000000)⟩, ⟨248, true, (28057/125000)⟩, ⟨28, true, (85887/500000)⟩, ⟨589, true, (327277/1000000)⟩, ⟨158, true, (7419/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨168, true, (25987/125000)⟩, ⟨368, true, (160601/1000000)⟩, ⟨15, true, (55657/250000)⟩, ⟨59, true, (225943/1000000)⟩, ⟨248, true, (28057/125000)⟩, ⟨28, true, (85887/500000)⟩, ⟨589, true, (327277/1000000)⟩, ⟨158, true, (7419/15625)⟩, ⟨146, true, (22433/50000)⟩, ⟨456, true, (40487/125000)⟩, ⟨358, true, (85067/250000)⟩, ⟨134, true, (290503/500000)⟩, ⟨345, true, (65989/200000)⟩, ⟨259, true, (84629/200000)⟩, ⟨245, true, (414827/1000000)⟩, ⟨123, true, (287379/1000000)⟩, ⟨78, true, (5694/15625)⟩, ⟨18, true, (420249/1000000)⟩, ⟨58, true, (45327/62500)⟩, ⟨78, false, (221561/500000)⟩, ⟨14, true, (109617/200000)⟩, ⟨45, true, (121559/250000)⟩, ⟨37, true, (332517/1000000)⟩, ⟨13, true, (314973/1000000)⟩, ⟨34, true, (399581/1000000)⟩, ⟨27, true, (13997/50000)⟩, ⟨178, true, (14901/100000)⟩, ⟨237, true, (32983/250000)⟩, ⟨468, true, (58267/250000)⟩, ⟨167, true, (13133/50000)⟩, ⟨17, true, (72417/200000)⟩, ⟨369, true, (132427/1000000)⟩, ⟨356, true, (120719/500000)⟩, ⟨56, true, (194521/1000000)⟩, ⟨378, true, (38567/250000)⟩, ⟨457, true, (50839/500000)⟩, ⟨149, true, (143471/1000000)⟩, ⟨139, true, (170823/1000000)⟩, ⟨157, true, (116403/500000)⟩, ⟨57, true, (145779/500000)⟩, ⟨234, true, (7167/50000)⟩, ⟨126, true, (101379/1000000)⟩, ⟨246, true, (44217/250000)⟩, ⟨36, true, (19167/200000)⟩, ⟨589, false, (509806957627/1000000000000)⟩, ⟨578, false, (39957132393/250000000000)⟩, ⟨138, false, (27586337569/50000000000)⟩, ⟨358, false, (40967/100000)⟩, ⟨134, false, (38151473579/50000000000)⟩, ⟨345, false, (40967/100000)⟩, ⟨128, false, (377424394073/500000000000)⟩, ⟨259, false, (571331/1000000)⟩, ⟨249, false, (851136005867/1000000000000)⟩, ⟨124, false, (408092872243/500000000000)⟩, ⟨18, false, (665607/1000000)⟩, ⟨58, false, (5173/6250)⟩, ⟨48, false, (538733/1000000)⟩, ⟨14, false, (665607/1000000)⟩, ⟨37, false, (495219769807/1000000000000)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨35, false, (711053/1000000)⟩, ⟨34, false, (605752911631/1000000000000)⟩, ⟨25, false, (238378828609/500000000000)⟩, ⟨24, false, (23753597021/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (94336283401/1000000000000)⟩, ⟨145, true, (11848526421/50000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (59033/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (61474860243/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (247523679/1562500000)⟩, ⟨35, true, (59033/100000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 28, 29, 31, 33, 39, 40, 41, 43, 44, 45, 47, 49, 50, 51, 53, 54, 57, 58, 59, 63, 65, 66, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 100, 102, 103, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [62, 76, 33, 87, 24, 40, 12], ⟨346, true, (57431/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [63, 77, 34, 88, 23, 28, 73], ⟨367, true, (77803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [63, 1, 86, 45, 25, 22], ⟨16, true, (33767/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 35, 36, 46, 85, 40, 69], ⟨169, true, (114289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [63, 75, 1, 47, 43, 76, 42], ⟨567, true, (80163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [64, 76, 2, 48, 23, 15, 12], ⟨568, true, (221579/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 77, 3, 49, 22, 40, 32], ⟨678, true, (192837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [65, 5, 88, 50, 9, 80, 45], ⟨156, true, (5873/20000)⟩⟩]
def state10 : List Endpoint := [⟨156, true, (5873/20000)⟩, ⟨678, true, (192837/1000000)⟩, ⟨568, true, (221579/500000)⟩, ⟨567, true, (80163/500000)⟩, ⟨169, true, (114289/1000000)⟩, ⟨16, true, (33767/250000)⟩, ⟨367, true, (77803/500000)⟩, ⟨346, true, (57431/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [65, 76, 38, 91, 32, 19], ⟨347, true, (137009/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [65, 37, 89, 93, 30, 27], ⟨56, true, (52283/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [66, 38, 90, 94, 30, 27], ⟨16, true, (4179/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [66, 5, 91, 1, 97, 96], ⟨36, true, (106357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [67, 77, 28, 51, 97, 22], ⟨378, true, (33523/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 13, 93, 2, 101, 28, 92], ⟨236, true, (120159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [33, 7, 94, 95, 39, 19], ⟨26, true, (94803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [34, 8, 95, 96, 54, 33], ⟨56, true, (106699/500000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (106699/500000)⟩, ⟨26, true, (94803/1000000)⟩, ⟨236, true, (120159/1000000)⟩, ⟨378, true, (33523/200000)⟩, ⟨36, true, (106357/1000000)⟩, ⟨16, true, (4179/25000)⟩, ⟨56, true, (52283/250000)⟩, ⟨347, true, (137009/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨56, true, (106699/500000)⟩, ⟨26, true, (94803/1000000)⟩, ⟨236, true, (120159/1000000)⟩, ⟨378, true, (33523/200000)⟩, ⟨36, true, (106357/1000000)⟩, ⟨347, true, (137009/1000000)⟩, ⟨156, true, (5873/20000)⟩, ⟨678, true, (192837/1000000)⟩, ⟨567, true, (80163/500000)⟩, ⟨169, true, (114289/1000000)⟩, ⟨368, true, (160601/1000000)⟩, ⟨59, true, (225943/1000000)⟩, ⟨248, true, (28057/125000)⟩, ⟨589, true, (327277/1000000)⟩, ⟨158, true, (7419/15625)⟩, ⟨146, true, (22433/50000)⟩, ⟨456, true, (40487/125000)⟩, ⟨358, true, (85067/250000)⟩, ⟨259, true, (84629/200000)⟩, ⟨245, true, (414827/1000000)⟩, ⟨78, true, (5694/15625)⟩, ⟨58, true, (45327/62500)⟩, ⟨78, false, (221561/500000)⟩, ⟨14, true, (109617/200000)⟩, ⟨178, true, (14901/100000)⟩, ⟨167, true, (13133/50000)⟩, ⟨369, true, (132427/1000000)⟩, ⟨356, true, (120719/500000)⟩, ⟨457, true, (50839/500000)⟩, ⟨149, true, (143471/1000000)⟩, ⟨126, true, (101379/1000000)⟩, ⟨246, true, (44217/250000)⟩, ⟨589, false, (509806957627/1000000000000)⟩, ⟨578, false, (39957132393/250000000000)⟩, ⟨138, false, (27586337569/50000000000)⟩, ⟨358, false, (40967/100000)⟩, ⟨134, false, (38151473579/50000000000)⟩, ⟨345, false, (40967/100000)⟩, ⟨128, false, (377424394073/500000000000)⟩, ⟨259, false, (571331/1000000)⟩, ⟨249, false, (851136005867/1000000000000)⟩, ⟨124, false, (408092872243/500000000000)⟩, ⟨58, false, (5173/6250)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨35, false, (711053/1000000)⟩, ⟨25, false, (238378828609/500000000000)⟩, ⟨24, false, (23753597021/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (94336283401/1000000000000)⟩, ⟨145, true, (11848526421/50000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (59033/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (61474860243/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (247523679/1562500000)⟩, ⟨35, true, (59033/100000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 17, 19, 20, 22, 23, 24, 25, 26, 29, 30, 32, 34, 35, 36, 42, 45, 47, 48, 51, 52, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [22, 7, 63, 64, 44, 55, 17], ⟨356, false, (160829/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [23, 8, 64, 65, 43, 34], ⟨568, false, (513807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [43, 17, 32, 33, 42, 60], ⟨269, false, (172179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [44, 18, 33, 34, 63, 32], ⟨469, true, (51573/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 19, 34, 35, 22, 56, 53], ⟨569, true, (274647/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [44, 0, 62, 64, 50, 16], ⟨56, false, (284769/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [45, 1, 63, 65, 25, 66], ⟨246, true, (45123/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [46, 2, 64, 66, 48, 60, 36], ⟨146, false, (97709/200000)⟩⟩]
def state12 : List Endpoint := [⟨146, false, (97709/200000)⟩, ⟨246, true, (45123/250000)⟩, ⟨56, false, (284769/1000000)⟩, ⟨569, true, (274647/1000000)⟩, ⟨469, true, (51573/125000)⟩, ⟨269, false, (172179/1000000)⟩, ⟨568, false, (513807/1000000)⟩, ⟨356, false, (160829/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [47, 3, 65, 67, 48, 60], ⟨469, false, (558689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 37, 64, 14, 11, 2, 68], ⟨267, true, (59801/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [47, 38, 65, 15, 36, 6, 5], ⟨679, true, (243589/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [46, 59, 14, 66, 79, 32], ⟨57, true, (37331/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [47, 60, 15, 67, 79, 54], ⟨78, false, (103983/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [48, 61, 16, 68, 69, 27], ⟨157, true, (1209/5000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 39, 64, 65, 75, 7], ⟨247, true, (166469/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 40, 65, 66, 55, 73, 12], ⟨279, false, (536461/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, false, (536461/1000000)⟩, ⟨247, true, (166469/1000000)⟩, ⟨157, true, (1209/5000)⟩, ⟨78, false, (103983/250000)⟩, ⟨57, true, (37331/125000)⟩, ⟨679, true, (243589/1000000)⟩, ⟨267, true, (59801/500000)⟩, ⟨469, false, (558689/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [8, 41, 66, 67, 52, 70], ⟨137, false, (56853/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [9, 42, 67, 68, 70, 33], ⟨457, true, (106767/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 43, 68, 69, 10], ⟨167, false, (60509/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,9, false⟩, [17, 26, 67, 27, 14, 32], ⟨579, true, (151833/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 67, 0, 68, 47, 30, 46], ⟨367, true, (160703/1000000)⟩⟩, ⟨.polynomial 1, [22, 21, 80], ⟨25, true, (401201/1000000)⟩⟩, ⟨.polynomial 75, [26, 86, 1], ⟨37, true, (18003/50000)⟩⟩, ⟨.polynomial 3, [88, 11, 5], ⟨45, true, (99683/200000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (99683/200000)⟩, ⟨37, true, (18003/50000)⟩, ⟨25, true, (401201/1000000)⟩, ⟨367, true, (160703/1000000)⟩, ⟨579, true, (151833/1000000)⟩, ⟨167, false, (60509/200000)⟩, ⟨457, true, (106767/1000000)⟩, ⟨137, false, (56853/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨45, true, (99683/200000)⟩, ⟨37, true, (18003/50000)⟩, ⟨25, true, (401201/1000000)⟩, ⟨167, false, (60509/200000)⟩, ⟨137, false, (56853/125000)⟩, ⟨279, false, (536461/1000000)⟩, ⟨247, true, (166469/1000000)⟩, ⟨157, true, (1209/5000)⟩, ⟨78, false, (103983/250000)⟩, ⟨57, true, (37331/125000)⟩, ⟨679, true, (243589/1000000)⟩, ⟨267, true, (59801/500000)⟩, ⟨469, false, (558689/1000000)⟩, ⟨246, true, (45123/250000)⟩, ⟨56, false, (284769/1000000)⟩, ⟨568, false, (513807/1000000)⟩, ⟨356, false, (160829/500000)⟩, ⟨236, true, (120159/1000000)⟩, ⟨378, true, (33523/200000)⟩, ⟨156, true, (5873/20000)⟩, ⟨678, true, (192837/1000000)⟩, ⟨567, true, (80163/500000)⟩, ⟨169, true, (114289/1000000)⟩, ⟨368, true, (160601/1000000)⟩, ⟨248, true, (28057/125000)⟩, ⟨146, true, (22433/50000)⟩, ⟨78, true, (5694/15625)⟩, ⟨14, true, (109617/200000)⟩, ⟨178, true, (14901/100000)⟩, ⟨167, true, (13133/50000)⟩, ⟨369, true, (132427/1000000)⟩, ⟨126, true, (101379/1000000)⟩, ⟨138, false, (27586337569/50000000000)⟩, ⟨358, false, (40967/100000)⟩, ⟨128, false, (377424394073/500000000000)⟩, ⟨249, false, (851136005867/1000000000000)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨35, false, (711053/1000000)⟩, ⟨25, false, (238378828609/500000000000)⟩, ⟨24, false, (23753597021/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (59033/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (61474860243/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (247523679/1562500000)⟩, ⟨35, true, (59033/100000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 23, 26, 27, 30, 31, 32, 33, 34, 36, 39, 44, 47, 48, 49, 50, 54, 58, 59, 62, 64, 67, 68, 69, 70, 72, 74, 78, 79, 80, 81, 82, 83, 86, 87, 88, 90, 91, 92, 93] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [9, 26, 40], ⟨58, true, (23627/31250)⟩⟩, ⟨.polynomial 77, [51, 50, 21], ⟨78, true, (378837/1000000)⟩⟩, ⟨.polynomial 77, [10, 52, 51], ⟨678, false, (57483/250000)⟩⟩, ⟨.polynomial 78, [20, 34, 45], ⟨123, true, (157269/500000)⟩⟩, ⟨.polynomial 79, [21, 49, 34], ⟨239, true, (172793/500000)⟩⟩, ⟨.polynomial 80, [18, 36, 30], ⟨124, true, (730531/1000000)⟩⟩, ⟨.polynomial 81, [53, 37, 25], ⟨125, true, (488029/1000000)⟩⟩, ⟨.polynomial 82, [38, 18, 36], ⟨127, true, (483641/1000000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (483641/1000000)⟩, ⟨125, true, (488029/1000000)⟩, ⟨124, true, (730531/1000000)⟩, ⟨239, true, (172793/500000)⟩, ⟨123, true, (157269/500000)⟩, ⟨678, false, (57483/250000)⟩, ⟨78, true, (378837/1000000)⟩, ⟨58, true, (23627/31250)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [19, 53, 18], ⟨279, true, (456191/1000000)⟩⟩, ⟨.polynomial 6, [52, 27, 49], ⟨358, true, (70723/200000)⟩⟩, ⟨.polynomial 84, [17, 50, 38], ⟨158, true, (48381/100000)⟩⟩, ⟨.polynomial 85, [32, 51, 31], ⟨568, true, (446163/1000000)⟩⟩, ⟨.polynomial 86, [66, 11, 14, 64, 49], ⟨28, true, (18827/100000)⟩⟩, ⟨.polynomial 87, [14, 62, 65, 63, 21], ⟨36, true, (14491/125000)⟩⟩, ⟨.polynomial 12, [23, 63, 13, 64, 22], ⟨56, true, (235827/1000000)⟩⟩, ⟨.polynomial 88, [11, 39, 63, 9, 49], ⟨234, true, (45883/250000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (45883/250000)⟩, ⟨56, true, (235827/1000000)⟩, ⟨36, true, (14491/125000)⟩, ⟨28, true, (18827/100000)⟩, ⟨568, true, (446163/1000000)⟩, ⟨158, true, (48381/100000)⟩, ⟨358, true, (70723/200000)⟩, ⟨279, true, (456191/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [0, 7, 11, 22, 51], ⟨237, true, (4149/25000)⟩⟩, ⟨.polynomial 90, [9, 62, 63, 28, 22], ⟨126, true, (55627/500000)⟩⟩, ⟨.polynomial 91, [54, 34, 71, 60, 62], ⟨36, false, (82441/500000)⟩⟩, ⟨.polynomial 16, [15, 9, 67, 63, 51], ⟨235, true, (150551/500000)⟩⟩, ⟨.polynomial 92, [64, 43, 10, 62, 36], ⟨138, true, (198493/500000)⟩⟩, ⟨.polynomial 93, [74, 68, 6, 1, 59], ⟨356, true, (264093/1000000)⟩⟩, ⟨.polynomial 94, [60, 37, 21, 69, 7], ⟨258, false, (29623/40000)⟩⟩, ⟨.polynomial 22, [67, 63, 66, 12, 56], ⟨157, true, (121921/500000)⟩⟩]
def state17 : List Endpoint := [⟨157, true, (121921/500000)⟩, ⟨258, false, (29623/40000)⟩, ⟨356, true, (264093/1000000)⟩, ⟨138, true, (198493/500000)⟩, ⟨235, true, (150551/500000)⟩, ⟨36, false, (82441/500000)⟩, ⟨126, true, (55627/500000)⟩, ⟨237, true, (4149/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨157, true, (121921/500000)⟩, ⟨258, false, (29623/40000)⟩, ⟨356, true, (264093/1000000)⟩, ⟨138, true, (198493/500000)⟩, ⟨235, true, (150551/500000)⟩, ⟨36, false, (82441/500000)⟩, ⟨126, true, (55627/500000)⟩, ⟨237, true, (4149/25000)⟩, ⟨56, true, (235827/1000000)⟩, ⟨36, true, (14491/125000)⟩, ⟨28, true, (18827/100000)⟩, ⟨568, true, (446163/1000000)⟩, ⟨358, true, (70723/200000)⟩, ⟨127, true, (483641/1000000)⟩, ⟨125, true, (488029/1000000)⟩, ⟨678, false, (57483/250000)⟩, ⟨78, true, (378837/1000000)⟩, ⟨58, true, (23627/31250)⟩, ⟨45, true, (99683/200000)⟩, ⟨167, false, (60509/200000)⟩, ⟨137, false, (56853/125000)⟩, ⟨267, true, (59801/500000)⟩, ⟨469, false, (558689/1000000)⟩, ⟨56, false, (284769/1000000)⟩, ⟨356, false, (160829/500000)⟩, ⟨236, true, (120159/1000000)⟩, ⟨169, true, (114289/1000000)⟩, ⟨368, true, (160601/1000000)⟩, ⟨146, true, (22433/50000)⟩, ⟨14, true, (109617/200000)⟩, ⟨358, false, (40967/100000)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨35, false, (711053/1000000)⟩, ⟨25, false, (238378828609/500000000000)⟩, ⟨24, false, (23753597021/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (59033/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 21, 22, 23, 24, 27, 28, 35, 36, 38, 40, 41, 46, 47, 49, 51, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [2, 35, 38, 11, 30], ⟨567, true, (40309/250000)⟩⟩, ⟨.polynomial 96, [10, 42, 9, 26, 25], ⟨26, true, (121613/1000000)⟩⟩, ⟨.polynomial 97, [0, 29, 45, 27, 7], ⟨268, true, (186229/1000000)⟩⟩, ⟨.polynomial 98, [47, 0, 46, 24, 18], ⟨26, true, (61849/500000)⟩⟩, ⟨.polynomial 99, [48, 15, 47, 3, 19], ⟨56, true, (245673/1000000)⟩⟩, ⟨.polynomial 100, [11, 41, 26, 33, 24], ⟨246, true, (105781/500000)⟩⟩, ⟨.polynomial 101, [0, 32, 46, 34, 28], ⟨126, true, (58981/500000)⟩⟩, ⟨.polynomial 102, [14, 7, 20, 45, 27], ⟨257, true, (187867/1000000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (187867/1000000)⟩, ⟨126, true, (58981/500000)⟩, ⟨246, true, (105781/500000)⟩, ⟨56, true, (245673/1000000)⟩, ⟨26, true, (61849/500000)⟩, ⟨268, true, (186229/1000000)⟩, ⟨26, true, (121613/1000000)⟩, ⟨567, true, (40309/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 103, [18, 20, 25, 50, 9], ⟨38, true, (184841/1000000)⟩⟩, ⟨.polynomial 104, [23, 54, 2, 27, 50, 38, 43], ⟨156, true, (326587/1000000)⟩⟩, ⟨.polynomial 105, [14, 53, 22, 6, 52, 5, 15], ⟨258, true, (143423/250000)⟩⟩, ⟨.polynomial 29, [3, 54, 46, 7, 0, 55, 34], ⟨278, true, (289107/1000000)⟩⟩, ⟨.polynomial 106, [27, 45, 28, 53, 55, 4, 56], ⟨258, false, (306013/500000)⟩⟩, ⟨.polynomial 107, [25, 9, 30, 38, 4, 54, 45], ⟨268, true, (213457/1000000)⟩⟩, ⟨.polynomial 108, [53, 0, 4, 56, 51, 3, 38], ⟨128, true, (326023/500000)⟩⟩, ⟨.polynomial 109, [54, 3, 15, 57, 53, 0, 2], ⟨137, true, (25937/62500)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (25937/62500)⟩, ⟨128, true, (326023/500000)⟩, ⟨268, true, (213457/1000000)⟩, ⟨258, false, (306013/500000)⟩, ⟨278, true, (289107/1000000)⟩, ⟨258, true, (143423/250000)⟩, ⟨156, true, (326587/1000000)⟩, ⟨38, true, (184841/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨137, true, (25937/62500)⟩, ⟨138, true, (198493/500000)⟩, ⟨678, false, (57483/250000)⟩, ⟨78, true, (378837/1000000)⟩, ⟨13, false, (473281854171/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 19, 31, 32, 47, 53, 59, 60] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [2, 4, 3, 5, 6, 0, 1], ⟨67, false, (22039/250000)⟩⟩]
def state20 : List Endpoint := [⟨67, false, (22039/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 8) (u := 0) (low := (93/1000)) (high := (22039/250000))
    hstate20 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  exact Stage2.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmpmp
