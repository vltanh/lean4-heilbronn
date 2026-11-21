module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppm

/-! The scalar contradiction of the HA/RE route BoundsRmpppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmppp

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((764425690369/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (2,1,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1825412263899/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,6,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((151622251101/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2098930779751/34512500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11826668926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht5 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (5,0,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb18 := (Bracket.fact (0,4,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,9⟩) ht18
      (by decide : Plucker.infer ⟨0,2,4,7,9⟩ tb18 = some (Bracket.fact (0,7,9) true))
  let tb19 := (Bracket.fact (0,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 75, 68], ⟨356, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [20, 68, 36], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [15, 70, 63], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [10, 57, 50], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [11, 57, 50], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [87, 71, 86, 79, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [84, 74, 83, 78, 23], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 7, [79, 73, 77, 75, 24], ⟨68, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨68, true, (131143/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨146, false, (100899/200000)⟩, ⟨568, false, (138099/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨356, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 60, 64, 63, 11], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 9, [64, 52, 63, 54, 14], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [92, 44, 87, 66, 20], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 11, [68, 49, 67, 52, 22], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 12, [83, 63, 81, 65, 32], ⟨479, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [93, 41, 76, 68, 29], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 14, [90, 38, 77, 51, 28], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 15, [69, 48, 5, 55, 11], ⟨236, true, (4341/40000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (4341/40000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (131143/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108087/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 62, 80, 69, 11], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [84, 48, 76, 52, 15], ⟨579, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [7, 48, 84, 56, 33], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 19, [70, 43, 5, 48, 23], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [42, 11, 51, 75, 5, 73, 25], ⟨137, true, (11977/125000)⟩⟩, ⟨.polynomial 21, [62, 64, 54, 72, 61, 7, 29], ⟨146, true, (175753/1000000)⟩⟩, ⟨.polynomial 22, [59, 65, 55, 70, 58, 8, 30], ⟨156, true, (62249/500000)⟩⟩, ⟨.polynomial 23, [85, 4, 44, 100, 15, 58, 22], ⟨78, true, (15537/125000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (15537/125000)⟩, ⟨156, true, (62249/500000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨137, true, (11977/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 57, 92, 65, 96, 61, 42], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 25, [93, 4, 87, 62, 92, 58, 43], ⟨567, true, (28613/250000)⟩⟩, ⟨.polynomial 26, [80, 11, 69, 67, 77, 59, 35], ⟨469, true, (25263/125000)⟩⟩, ⟨.polynomial 27, [77, 12, 70, 64, 75, 60, 36], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 28, [9, 93, 94, 61, 17, 5, 47], ⟨168, true, (97811/1000000)⟩⟩, ⟨.polynomial 29, [106, 50, 10, 91, 18, 3, 42], ⟨367, true, (96697/1000000)⟩⟩, ⟨.polynomial 30, [10, 74, 16, 57, 81, 53, 37], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 31, [108, 52, 66, 23, 98, 63, 28], ⟨37, true, (18589/125000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (18589/125000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (96697/1000000)⟩, ⟨168, true, (97811/1000000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (28613/250000)⟩, ⟨456, true, (40647/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (18589/125000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (96697/1000000)⟩, ⟨168, true, (97811/1000000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (28613/250000)⟩, ⟨456, true, (40647/250000)⟩, ⟨78, true, (15537/125000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨236, true, (4341/40000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (131143/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 65, 67, 69, 70, 71, 73, 74, 75, 76, 81, 82, 83, 85, 86, 87, 88, 90, 92, 94, 95, 97, 98, 100, 103, 104, 109, 111, 112, 113, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 76, 65], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 33, [1, 77, 58], ⟨34, true, (41839/125000)⟩⟩, ⟨.polynomial 34, [79, 77, 9], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 35, [80, 76, 12], ⟨14, true, (361753/1000000)⟩⟩, ⟨.polynomial 36, [81, 74, 9], ⟨49, true, (48513/125000)⟩⟩, ⟨.polynomial 37, [81, 13, 52], ⟨48, true, (38787/125000)⟩⟩, ⟨.polynomial 38, [81, 77, 12], ⟨57, true, (75113/250000)⟩⟩, ⟨.polynomial 39, [78, 77, 8], ⟨79, true, (140159/500000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (140159/500000)⟩, ⟨57, true, (75113/250000)⟩, ⟨48, true, (38787/125000)⟩, ⟨49, true, (48513/125000)⟩, ⟨14, true, (361753/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (41839/125000)⟩, ⟨24, true, (288863/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 28, 61], ⟨123, true, (76191/250000)⟩⟩, ⟨.polynomial 41, [37, 69, 14], ⟨246, false, (581391/1000000)⟩⟩, ⟨.polynomial 42, [73, 70, 14], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 43, [31, 72, 56], ⟨127, true, (289239/1000000)⟩⟩, ⟨.polynomial 44, [69, 14, 61], ⟨346, true, (282697/1000000)⟩⟩, ⟨.polynomial 45, [70, 65, 30], ⟨349, true, (317143/1000000)⟩⟩, ⟨.polynomial 46, [68, 16, 20], ⟨356, true, (304149/1000000)⟩⟩, ⟨.polynomial 47, [69, 67, 27], ⟨359, true, (288863/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (288863/1000000)⟩, ⟨356, true, (304149/1000000)⟩, ⟨349, true, (317143/1000000)⟩, ⟨346, true, (282697/1000000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨246, false, (581391/1000000)⟩, ⟨123, true, (76191/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [64, 6], ⟨248, true, (60219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [60, 82, 93, 30, 13, 84], ⟨147, true, (142297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [61, 83, 94, 31, 13, 82], ⟨479, true, (18231/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 4, 94, 40, 91, 34, 65], ⟨169, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, false⟩, [62, 74, 13, 20, 61, 57], ⟨17, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [63, 75, 14, 21, 95, 32], ⟨578, true, (107133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 76, 15, 22, 94, 37, 68], ⟨179, true, (3829/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 76, 96, 44, 15, 75, 0], ⟨679, true, (59969/500000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (59969/500000)⟩, ⟨179, true, (3829/40000)⟩, ⟨578, true, (107133/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨479, true, (18231/125000)⟩, ⟨147, true, (142297/1000000)⟩, ⟨248, true, (60219/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [64, 31, 99, 101, 22, 102], ⟨36, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 32, 100, 102, 19, 99], ⟨68, true, (135361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [66, 33, 101, 103, 68, 85], ⟨356, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [67, 34, 102, 104, 65, 51], ⟨468, false, (122677/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [68, 35, 103, 105, 64, 79], ⟨568, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 32, 3, 102, 111, 20, 97], ⟨236, true, (131067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 83, 50, 0, 94, 16, 40], ⟨469, true, (43213/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [63, 84, 51, 1, 20, 15, 77], ⟨569, true, (38243/250000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (38243/250000)⟩, ⟨469, true, (43213/200000)⟩, ⟨236, true, (131067/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨356, false, (77947/125000)⟩, ⟨68, true, (135361/1000000)⟩, ⟨36, true, (34663/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 14, 20, 97, 100, 88, 50], ⟨378, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [23, 82, 94, 98, 22, 83, 1], ⟨579, true, (135893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 3, 94, 100, 114, 30, 106], ⟨16, true, (24303/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [63, 4, 95, 101, 63], ⟨246, false, (56743/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [64, 5, 96, 102, 103, 52], ⟨126, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 18, 89, 94, 90, 46, 17], ⟨167, true, (12801/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 44, 40, 92, 94, 89, 86], ⟨478, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [11, 83, 0, 88, 38, 118, 61], ⟨27, true, (15531/125000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (15531/125000)⟩, ⟨478, true, (6037/50000)⟩, ⟨167, true, (12801/125000)⟩, ⟨126, true, (1634/15625)⟩, ⟨246, false, (56743/100000)⟩, ⟨16, true, (24303/200000)⟩, ⟨579, true, (135893/1000000)⟩, ⟨378, true, (93843/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (15531/125000)⟩, ⟨478, true, (6037/50000)⟩, ⟨167, true, (12801/125000)⟩, ⟨126, true, (1634/15625)⟩, ⟨246, false, (56743/100000)⟩, ⟨16, true, (24303/200000)⟩, ⟨579, true, (135893/1000000)⟩, ⟨378, true, (93843/1000000)⟩, ⟨569, true, (38243/250000)⟩, ⟨469, true, (43213/200000)⟩, ⟨236, true, (131067/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨68, true, (135361/1000000)⟩, ⟨36, true, (34663/250000)⟩, ⟨679, true, (59969/500000)⟩, ⟨179, true, (3829/40000)⟩, ⟨578, true, (107133/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨248, true, (60219/500000)⟩, ⟨346, true, (282697/1000000)⟩, ⟨57, true, (75113/250000)⟩, ⟨45, true, (87147/250000)⟩, ⟨367, true, (96697/1000000)⟩, ⟨567, true, (28613/250000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 33, 37, 42, 46, 49, 50, 51, 56, 59, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 50, 17, 25, 76, 14, 30], ⟨37, true, (96349/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [12, 51, 18, 26, 73, 14], ⟨78, true, (15741/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 52, 19, 27, 71, 12, 70], ⟨237, true, (25411/200000)⟩⟩, ⟨.polynomial 49, [73, 27], ⟨35, true, (696547/1000000)⟩⟩, ⟨.polynomial 50, [56, 6], ⟨124, true, (351129/500000)⟩⟩, ⟨.polynomial 51, [57, 20], ⟨249, true, (179947/250000)⟩⟩, ⟨.polynomial 52, [6, 80, 72], ⟨24, true, (38781/125000)⟩⟩, ⟨.polynomial 53, [6, 81, 67], ⟨34, true, (189349/500000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (189349/500000)⟩, ⟨24, true, (38781/125000)⟩, ⟨249, true, (179947/250000)⟩, ⟨124, true, (351129/500000)⟩, ⟨35, true, (696547/1000000)⟩, ⟨237, true, (25411/200000)⟩, ⟨78, true, (15741/125000)⟩, ⟨37, true, (96349/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [22, 13, 64], ⟨13, true, (353167/1000000)⟩⟩, ⟨.polynomial 55, [84, 14, 35], ⟨14, true, (97567/250000)⟩⟩, ⟨.polynomial 56, [84, 8, 11], ⟨48, true, (84917/250000)⟩⟩, ⟨.polynomial 57, [16, 81, 13], ⟨17, true, (316923/1000000)⟩⟩, ⟨.polynomial 58, [9, 76, 69], ⟨235, true, (62611/200000)⟩⟩, ⟨.polynomial 59, [23, 16, 69], ⟨123, true, (328643/1000000)⟩⟩, ⟨.polynomial 60, [79, 76, 22], ⟨259, true, (84743/250000)⟩⟩, ⟨.polynomial 61, [72, 70, 21], ⟨359, true, (321893/1000000)⟩⟩]
def state10 : List Endpoint := [⟨359, true, (321893/1000000)⟩, ⟨259, true, (84743/250000)⟩, ⟨123, true, (328643/1000000)⟩, ⟨235, true, (62611/200000)⟩, ⟨17, true, (316923/1000000)⟩, ⟨48, true, (84917/250000)⟩, ⟨14, true, (97567/250000)⟩, ⟨13, true, (353167/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [68, 17, 66], ⟨468, true, (15337/50000)⟩⟩, ⟨.polynomial 5, [97, 89, 96, 47, 65], ⟨28, true, (1634/15625)⟩⟩, ⟨.polynomial 6, [10, 91, 14, 93, 64], ⟨36, true, (36231/250000)⟩⟩, ⟨.polynomial 7, [94, 91, 8, 92, 65], ⟨68, true, (3483/25000)⟩⟩, ⟨.polynomial 8, [6, 40, 88, 15, 53], ⟨234, true, (12529/100000)⟩⟩, ⟨.polynomial 9, [16, 83, 88, 50, 56], ⟨126, true, (26363/250000)⟩⟩, ⟨.polynomial 10, [102, 50, 18, 90, 62], ⟨38, true, (49049/500000)⟩⟩, ⟨.polynomial 11, [9, 82, 91, 84, 64], ⟨138, true, (53973/500000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (53973/500000)⟩, ⟨38, true, (49049/500000)⟩, ⟨126, true, (26363/250000)⟩, ⟨234, true, (12529/100000)⟩, ⟨68, true, (3483/25000)⟩, ⟨36, true, (36231/250000)⟩, ⟨28, true, (1634/15625)⟩, ⟨468, true, (15337/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [90, 33, 18, 76, 28], ⟨479, true, (153383/1000000)⟩⟩, ⟨.polynomial 13, [103, 52, 96, 20, 70], ⟨129, true, (98803/1000000)⟩⟩, ⟨.polynomial 14, [17, 77, 97, 84, 69], ⟨139, true, (55701/500000)⟩⟩, ⟨.polynomial 18, [4, 81, 99, 86, 71], ⟨358, true, (9783/100000)⟩⟩, ⟨.polynomial 19, [22, 79, 2, 81, 62], ⟨149, true, (50551/500000)⟩⟩, ⟨.polynomial 64, [15, 104, 85, 22, 7, 21, 74], ⟨236, true, (65971/500000)⟩⟩, ⟨.polynomial 20, [46, 9, 85, 25, 3, 96, 65], ⟨137, true, (6251/62500)⟩⟩, ⟨.polynomial 21, [92, 93, 87, 25, 52, 5, 69], ⟨146, true, (90009/500000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (90009/500000)⟩, ⟨137, true, (6251/62500)⟩, ⟨236, true, (65971/500000)⟩, ⟨149, true, (50551/500000)⟩, ⟨358, true, (9783/100000)⟩, ⟨139, true, (55701/500000)⟩, ⟨129, true, (98803/1000000)⟩, ⟨479, true, (153383/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [102, 4, 82, 28, 12, 89, 44], ⟨78, true, (139251/1000000)⟩⟩, ⟨.polynomial 24, [56, 89, 106, 94, 108, 91, 80], ⟨456, true, (86197/500000)⟩⟩, ⟨.polynomial 25, [107, 3, 104, 92, 56, 90, 81], ⟨567, true, (118067/1000000)⟩⟩, ⟨.polynomial 65, [58, 42, 89, 34, 24, 92, 77], ⟨347, true, (5863/62500)⟩⟩, ⟨.polynomial 29, [32, 86, 8, 106, 13, 1, 78], ⟨367, true, (97501/1000000)⟩⟩, ⟨.polynomial 66, [30, 56, 27, 99, 115, 46, 74], ⟨69, true, (97551/1000000)⟩⟩, ⟨.polynomial 33, [37, 112, 2], ⟨34, true, (189753/500000)⟩⟩, ⟨.polynomial 34, [114, 112, 5], ⟨45, true, (179197/500000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (179197/500000)⟩, ⟨34, true, (189753/500000)⟩, ⟨69, true, (97551/1000000)⟩, ⟨367, true, (97501/1000000)⟩, ⟨347, true, (5863/62500)⟩, ⟨567, true, (118067/1000000)⟩, ⟨456, true, (86197/500000)⟩, ⟨78, true, (139251/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨45, true, (179197/500000)⟩, ⟨34, true, (189753/500000)⟩, ⟨69, true, (97551/1000000)⟩, ⟨367, true, (97501/1000000)⟩, ⟨347, true, (5863/62500)⟩, ⟨567, true, (118067/1000000)⟩, ⟨456, true, (86197/500000)⟩, ⟨78, true, (139251/1000000)⟩, ⟨146, true, (90009/500000)⟩, ⟨236, true, (65971/500000)⟩, ⟨149, true, (50551/500000)⟩, ⟨358, true, (9783/100000)⟩, ⟨139, true, (55701/500000)⟩, ⟨129, true, (98803/1000000)⟩, ⟨479, true, (153383/1000000)⟩, ⟨138, true, (53973/500000)⟩, ⟨38, true, (49049/500000)⟩, ⟨126, true, (26363/250000)⟩, ⟨36, true, (36231/250000)⟩, ⟨28, true, (1634/15625)⟩, ⟨468, true, (15337/50000)⟩, ⟨359, true, (321893/1000000)⟩, ⟨259, true, (84743/250000)⟩, ⟨235, true, (62611/200000)⟩, ⟨17, true, (316923/1000000)⟩, ⟨24, true, (38781/125000)⟩, ⟨249, true, (179947/250000)⟩, ⟨124, true, (351129/500000)⟩, ⟨35, true, (696547/1000000)⟩, ⟨37, true, (96349/500000)⟩, ⟨27, true, (15531/125000)⟩, ⟨167, true, (12801/125000)⟩, ⟨246, false, (56743/100000)⟩, ⟨16, true, (24303/200000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨679, true, (59969/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 33, 34, 35, 36, 39, 40, 42, 44, 45, 51, 52, 55, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [80, 33, 8], ⟨14, true, (394533/1000000)⟩⟩, ⟨.polynomial 38, [79, 76, 6], ⟨57, true, (304067/1000000)⟩⟩, ⟨.polynomial 39, [77, 4, 38], ⟨79, true, (310489/1000000)⟩⟩, ⟨.polynomial 40, [12, 20, 66], ⟨123, true, (165197/500000)⟩⟩, ⟨.polynomial 43, [21, 73, 35], ⟨127, true, (15043/50000)⟩⟩, ⟨.polynomial 44, [9, 8, 64], ⟨346, true, (284309/1000000)⟩⟩, ⟨.polynomial 45, [10, 68, 20], ⟨349, true, (340191/1000000)⟩⟩, ⟨.polynomial 46, [71, 10, 12], ⟨356, true, (38571/125000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (38571/125000)⟩, ⟨349, true, (340191/1000000)⟩, ⟨346, true, (284309/1000000)⟩, ⟨127, true, (15043/50000)⟩, ⟨123, true, (165197/500000)⟩, ⟨79, true, (310489/1000000)⟩, ⟨57, true, (304067/1000000)⟩, ⟨14, true, (394533/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [28, 40], ⟨248, true, (136599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [65, 81, 88, 39, 8, 36], ⟨147, true, (36957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 2, 88, 28, 86, 22, 68], ⟨169, true, (11869/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 75, 9, 40, 88, 22], ⟨578, true, (4303/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 76, 10, 41, 88, 24, 70], ⟨179, true, (99383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 76, 46, 31, 10, 75, 0], ⟨679, true, (15631/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [67, 20, 92, 94, 15, 42], ⟨36, true, (145033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 3, 22, 13, 99, 38, 89], ⟨237, true, (3199/25000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (3199/25000)⟩, ⟨36, true, (145033/1000000)⟩, ⟨679, true, (15631/125000)⟩, ⟨179, true, (99383/1000000)⟩, ⟨578, true, (4303/40000)⟩, ⟨169, true, (11869/125000)⟩, ⟨147, true, (36957/250000)⟩, ⟨248, true, (136599/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [53, 47, 91, 49, 100, 12, 0], ⟨236, true, (68811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 80, 34, 0, 43, 10, 27], ⟨469, true, (226483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 81, 35, 1, 40, 39, 76], ⟨569, true, (20529/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [63, 9, 14, 91, 61, 32], ⟨279, false, (625183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 10, 15, 92, 94, 86, 35], ⟨378, true, (18917/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [53, 80, 90, 93, 47, 3], ⟨479, true, (15509/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [54, 81, 91, 94, 44, 82, 3], ⟨579, true, (36247/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [65, 5, 91, 96, 65], ⟨246, false, (139253/250000)⟩⟩]
def state16 : List Endpoint := [⟨246, false, (139253/250000)⟩, ⟨579, true, (36247/250000)⟩, ⟨479, true, (15509/100000)⟩, ⟨378, true, (18917/200000)⟩, ⟨279, false, (625183/1000000)⟩, ⟨569, true, (20529/125000)⟩, ⟨469, true, (226483/1000000)⟩, ⟨236, true, (68811/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 6, 92, 97, 51, 37], ⟨126, true, (105963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [67, 7, 93, 98, 68, 63], ⟨468, false, (153337/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [6, 12, 94, 95, 108, 50, 102], ⟨16, true, (126309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 5, 89, 31, 90, 35, 16], ⟨167, true, (20603/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [63, 33, 31, 92, 94, 89, 48], ⟨478, true, (124877/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [3, 86, 0, 88, 54, 110, 48], ⟨27, true, (25539/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [64, 87, 18, 35, 58, 15, 46], ⟨37, true, (194809/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [65, 88, 19, 36, 54, 14, 105], ⟨237, true, (133251/1000000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (133251/1000000)⟩, ⟨37, true, (194809/1000000)⟩, ⟨27, true, (25539/200000)⟩, ⟨478, true, (124877/1000000)⟩, ⟨167, true, (20603/200000)⟩, ⟨16, true, (126309/1000000)⟩, ⟨468, false, (153337/250000)⟩, ⟨126, true, (105963/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨237, true, (133251/1000000)⟩, ⟨37, true, (194809/1000000)⟩, ⟨27, true, (25539/200000)⟩, ⟨478, true, (124877/1000000)⟩, ⟨167, true, (20603/200000)⟩, ⟨16, true, (126309/1000000)⟩, ⟨126, true, (105963/1000000)⟩, ⟨246, false, (139253/250000)⟩, ⟨579, true, (36247/250000)⟩, ⟨378, true, (18917/200000)⟩, ⟨569, true, (20529/125000)⟩, ⟨469, true, (226483/1000000)⟩, ⟨236, true, (68811/500000)⟩, ⟨36, true, (145033/1000000)⟩, ⟨679, true, (15631/125000)⟩, ⟨179, true, (99383/1000000)⟩, ⟨169, true, (11869/125000)⟩, ⟨248, true, (136599/1000000)⟩, ⟨346, true, (284309/1000000)⟩, ⟨57, true, (304067/1000000)⟩, ⟨45, true, (179197/500000)⟩, ⟨367, true, (97501/1000000)⟩, ⟨347, true, (5863/62500)⟩, ⟨78, true, (139251/1000000)⟩, ⟨146, true, (90009/500000)⟩, ⟨149, true, (50551/500000)⟩, ⟨358, true, (9783/100000)⟩, ⟨129, true, (98803/1000000)⟩, ⟨38, true, (49049/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 21, 23, 26, 30, 32, 35, 36, 39, 40, 42, 43, 45, 48, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [69, 21], ⟨35, true, (697351/1000000)⟩⟩, ⟨.polynomial 50, [54, 5], ⟨124, true, (140573/200000)⟩⟩, ⟨.polynomial 51, [55, 16], ⟨249, true, (362449/500000)⟩⟩, ⟨.polynomial 52, [5, 76, 69], ⟨24, true, (62739/200000)⟩⟩, ⟨.polynomial 53, [5, 77, 26], ⟨34, true, (381617/1000000)⟩⟩, ⟨.polynomial 54, [18, 10, 62], ⟨13, true, (182171/500000)⟩⟩, ⟨.polynomial 55, [80, 11, 30], ⟨14, true, (399327/1000000)⟩⟩, ⟨.polynomial 56, [80, 30, 10], ⟨48, true, (44641/125000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (44641/125000)⟩, ⟨14, true, (399327/1000000)⟩, ⟨13, true, (182171/500000)⟩, ⟨34, true, (381617/1000000)⟩, ⟨24, true, (62739/200000)⟩, ⟨249, true, (362449/500000)⟩, ⟨124, true, (140573/200000)⟩, ⟨35, true, (697351/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [13, 77, 12], ⟨17, true, (80581/250000)⟩⟩, ⟨.polynomial 58, [9, 73, 67], ⟨235, true, (319251/1000000)⟩⟩, ⟨.polynomial 59, [22, 16, 67], ⟨123, true, (67317/200000)⟩⟩, ⟨.polynomial 60, [76, 73, 21], ⟨259, true, (43779/125000)⟩⟩, ⟨.polynomial 67, [18, 75, 16], ⟨127, true, (150989/500000)⟩⟩, ⟨.polynomial 61, [71, 69, 21], ⟨359, true, (82747/250000)⟩⟩, ⟨.polynomial 62, [67, 17, 65], ⟨468, true, (310877/1000000)⟩⟩, ⟨.polynomial 5, [93, 86, 92, 43, 64], ⟨28, true, (52431/500000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (52431/500000)⟩, ⟨468, true, (310877/1000000)⟩, ⟨359, true, (82747/250000)⟩, ⟨127, true, (150989/500000)⟩, ⟨259, true, (43779/125000)⟩, ⟨123, true, (67317/200000)⟩, ⟨235, true, (319251/1000000)⟩, ⟨17, true, (80581/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [11, 88, 15, 90, 63], ⟨36, true, (72713/500000)⟩⟩, ⟨.polynomial 7, [91, 88, 9, 89, 64], ⟨68, true, (141673/1000000)⟩⟩, ⟨.polynomial 8, [7, 35, 86, 16, 52], ⟨234, true, (66499/500000)⟩⟩, ⟨.polynomial 9, [17, 81, 86, 46, 55], ⟨126, true, (106027/1000000)⟩⟩, ⟨.polynomial 10, [98, 46, 19, 88, 61], ⟨38, true, (98211/1000000)⟩⟩, ⟨.polynomial 11, [10, 81, 89, 82, 63], ⟨138, true, (21813/200000)⟩⟩, ⟨.polynomial 63, [88, 33, 19, 75, 29], ⟨479, true, (39711/250000)⟩⟩, ⟨.polynomial 13, [99, 48, 93, 21, 69], ⟨129, true, (3103/31250)⟩⟩]
def state20 : List Endpoint := [⟨129, true, (3103/31250)⟩, ⟨479, true, (39711/250000)⟩, ⟨138, true, (21813/200000)⟩, ⟨38, true, (98211/1000000)⟩, ⟨126, true, (106027/1000000)⟩, ⟨234, true, (66499/500000)⟩, ⟨68, true, (141673/1000000)⟩, ⟨36, true, (72713/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [18, 76, 94, 83, 68], ⟨139, true, (112977/1000000)⟩⟩, ⟨.polynomial 18, [4, 80, 96, 85, 70], ⟨358, true, (24461/250000)⟩⟩, ⟨.polynomial 19, [23, 78, 2, 80, 61], ⟨149, true, (50897/500000)⟩⟩, ⟨.polynomial 68, [7, 100, 31, 23, 14, 101, 73], ⟨267, true, (93307/1000000)⟩⟩, ⟨.polynomial 20, [43, 9, 84, 26, 3, 94, 64], ⟨137, true, (25411/250000)⟩⟩, ⟨.polynomial 21, [90, 91, 86, 26, 47, 5, 68], ⟨146, true, (90523/500000)⟩⟩, ⟨.polynomial 23, [99, 4, 81, 29, 12, 88, 60], ⟨78, true, (34931/250000)⟩⟩, ⟨.polynomial 24, [51, 88, 103, 92, 105, 90, 79], ⟨456, true, (6951/40000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (6951/40000)⟩, ⟨78, true, (34931/250000)⟩, ⟨146, true, (90523/500000)⟩, ⟨137, true, (25411/250000)⟩, ⟨267, true, (93307/1000000)⟩, ⟨149, true, (50897/500000)⟩, ⟨358, true, (24461/250000)⟩, ⟨139, true, (112977/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [104, 3, 101, 91, 51, 89, 80], ⟨567, true, (59403/500000)⟩⟩, ⟨.polynomial 65, [53, 42, 88, 34, 25, 91, 76], ⟨347, true, (48619/500000)⟩⟩, ⟨.polynomial 29, [33, 85, 8, 103, 13, 1, 77], ⟨367, true, (19537/200000)⟩⟩, ⟨.polynomial 66, [31, 51, 28, 97, 111, 46, 73], ⟨69, true, (3137/31250)⟩⟩, ⟨.polynomial 33, [37, 109, 2], ⟨34, true, (385047/1000000)⟩⟩, ⟨.polynomial 34, [111, 109, 5], ⟨45, true, (14391/40000)⟩⟩, ⟨.polynomial 35, [112, 43, 8], ⟨14, true, (80071/200000)⟩⟩, ⟨.polynomial 38, [111, 108, 6], ⟨57, true, (152403/500000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (152403/500000)⟩, ⟨14, true, (80071/200000)⟩, ⟨45, true, (14391/40000)⟩, ⟨34, true, (385047/1000000)⟩, ⟨69, true, (3137/31250)⟩, ⟨367, true, (19537/200000)⟩, ⟨347, true, (48619/500000)⟩, ⟨567, true, (59403/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨57, true, (152403/500000)⟩, ⟨14, true, (80071/200000)⟩, ⟨45, true, (14391/40000)⟩, ⟨34, true, (385047/1000000)⟩, ⟨69, true, (3137/31250)⟩, ⟨367, true, (19537/200000)⟩, ⟨347, true, (48619/500000)⟩, ⟨567, true, (59403/500000)⟩, ⟨456, true, (6951/40000)⟩, ⟨78, true, (34931/250000)⟩, ⟨146, true, (90523/500000)⟩, ⟨267, true, (93307/1000000)⟩, ⟨149, true, (50897/500000)⟩, ⟨358, true, (24461/250000)⟩, ⟨139, true, (112977/1000000)⟩, ⟨129, true, (3103/31250)⟩, ⟨479, true, (39711/250000)⟩, ⟨138, true, (21813/200000)⟩, ⟨38, true, (98211/1000000)⟩, ⟨126, true, (106027/1000000)⟩, ⟨36, true, (72713/500000)⟩, ⟨28, true, (52431/500000)⟩, ⟨468, true, (310877/1000000)⟩, ⟨359, true, (82747/250000)⟩, ⟨259, true, (43779/125000)⟩, ⟨235, true, (319251/1000000)⟩, ⟨17, true, (80581/250000)⟩, ⟨24, true, (62739/200000)⟩, ⟨249, true, (362449/500000)⟩, ⟨124, true, (140573/200000)⟩, ⟨35, true, (697351/1000000)⟩, ⟨237, true, (133251/1000000)⟩, ⟨37, true, (194809/1000000)⟩, ⟨27, true, (25539/200000)⟩, ⟨167, true, (20603/200000)⟩, ⟨16, true, (126309/1000000)⟩, ⟨246, false, (139253/250000)⟩, ⟨236, true, (68811/500000)⟩, ⟨679, true, (15631/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 30, 31, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [77, 4, 38], ⟨79, true, (9951/31250)⟩⟩, ⟨.polynomial 40, [38, 20, 68], ⟨123, true, (336649/1000000)⟩⟩, ⟨.polynomial 69, [77, 13, 65], ⟨246, true, (279307/1000000)⟩⟩, ⟨.polynomial 43, [22, 14, 37], ⟨127, true, (302349/1000000)⟩⟩, ⟨.polynomial 70, [15, 76, 42], ⟨279, true, (62271/200000)⟩⟩, ⟨.polynomial 44, [11, 10, 68], ⟨346, true, (287923/1000000)⟩⟩, ⟨.polynomial 45, [12, 72, 22], ⟨349, true, (174541/500000)⟩⟩, ⟨.polynomial 46, [75, 12, 14], ⟨356, true, (309491/1000000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (309491/1000000)⟩, ⟨349, true, (174541/500000)⟩, ⟨346, true, (287923/1000000)⟩, ⟨279, true, (62271/200000)⟩, ⟨127, true, (302349/1000000)⟩, ⟨246, true, (279307/1000000)⟩, ⟨123, true, (336649/1000000)⟩, ⟨79, true, (9951/31250)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [30, 44], ⟨248, true, (141607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [69, 84, 90, 42, 10, 38], ⟨147, true, (74347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 2, 90, 30, 88, 24, 72], ⟨169, true, (95119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [70, 79, 11, 43, 90, 24], ⟨578, true, (53831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 80, 12, 44, 90, 26, 74], ⟨179, true, (99947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 80, 48, 33, 12, 79, 0], ⟨679, true, (15787/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [71, 22, 94, 96, 17, 44], ⟨36, true, (4559/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [56, 49, 92, 50, 101, 13, 46], ⟨236, true, (5601/40000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (5601/40000)⟩, ⟨36, true, (4559/31250)⟩, ⟨679, true, (15787/125000)⟩, ⟨179, true, (99947/1000000)⟩, ⟨578, true, (53831/500000)⟩, ⟨169, true, (95119/1000000)⟩, ⟨147, true, (74347/500000)⟩, ⟨248, true, (141607/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 83, 35, 0, 44, 9, 28], ⟨469, true, (229323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 84, 36, 1, 41, 40, 79], ⟨569, true, (167479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 8, 14, 93, 94, 88, 35], ⟨378, true, (5919/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [55, 82, 30, 94, 47, 2], ⟨479, true, (79659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [56, 83, 31, 95, 44, 84, 2], ⟨579, true, (148383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [67, 4, 93, 18, 67], ⟨246, false, (138543/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [68, 5, 94, 19, 51, 37], ⟨126, true, (106219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [69, 6, 95, 20, 70, 65], ⟨468, false, (153307/250000)⟩⟩]
def state25 : List Endpoint := [⟨468, false, (153307/250000)⟩, ⟨126, true, (106219/1000000)⟩, ⟨246, false, (138543/250000)⟩, ⟨579, true, (148383/1000000)⟩, ⟨479, true, (79659/500000)⟩, ⟨378, true, (5919/62500)⟩, ⟨569, true, (167479/1000000)⟩, ⟨469, true, (229323/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 4, 19, 99, 70], ⟨279, false, (624177/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 11, 97, 36, 109, 51, 103], ⟨16, true, (1987/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 6, 92, 32, 93, 36, 15], ⟨167, true, (51579/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [67, 34, 32, 95, 97, 92, 49], ⟨478, true, (62747/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [4, 89, 0, 91, 55, 111, 49], ⟨27, true, (32067/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [68, 90, 17, 36, 59, 14, 47], ⟨37, true, (195159/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [69, 91, 18, 37, 55, 14, 106], ⟨237, true, (134587/1000000)⟩⟩, ⟨.polynomial 49, [108, 36], ⟨35, true, (139507/200000)⟩⟩]
def state26 : List Endpoint := [⟨35, true, (139507/200000)⟩, ⟨237, true, (134587/1000000)⟩, ⟨37, true, (195159/1000000)⟩, ⟨27, true, (32067/250000)⟩, ⟨478, true, (62747/500000)⟩, ⟨167, true, (51579/500000)⟩, ⟨16, true, (1987/15625)⟩, ⟨279, false, (624177/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨35, true, (139507/200000)⟩, ⟨237, true, (134587/1000000)⟩, ⟨37, true, (195159/1000000)⟩, ⟨27, true, (32067/250000)⟩, ⟨478, true, (62747/500000)⟩, ⟨167, true, (51579/500000)⟩, ⟨16, true, (1987/15625)⟩, ⟨126, true, (106219/1000000)⟩, ⟨246, false, (138543/250000)⟩, ⟨579, true, (148383/1000000)⟩, ⟨378, true, (5919/62500)⟩, ⟨569, true, (167479/1000000)⟩, ⟨469, true, (229323/1000000)⟩, ⟨236, true, (5601/40000)⟩, ⟨36, true, (4559/31250)⟩, ⟨679, true, (15787/125000)⟩, ⟨179, true, (99947/1000000)⟩, ⟨169, true, (95119/1000000)⟩, ⟨248, true, (141607/1000000)⟩, ⟨346, true, (287923/1000000)⟩, ⟨246, true, (279307/1000000)⟩, ⟨57, true, (152403/500000)⟩, ⟨45, true, (14391/40000)⟩, ⟨347, true, (48619/500000)⟩, ⟨78, true, (34931/250000)⟩, ⟨146, true, (90523/500000)⟩, ⟨267, true, (93307/1000000)⟩, ⟨149, true, (50897/500000)⟩, ⟨358, true, (24461/250000)⟩, ⟨129, true, (3103/31250)⟩, ⟨38, true, (98211/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26, 29, 32, 34, 38, 41, 42, 43, 44, 45, 47, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [55, 5], ⟨124, true, (21969/31250)⟩⟩, ⟨.polynomial 51, [56, 16], ⟨249, true, (363073/500000)⟩⟩, ⟨.polynomial 52, [5, 75, 69], ⟨24, true, (78567/250000)⟩⟩, ⟨.polynomial 53, [5, 76, 26], ⟨34, true, (385397/1000000)⟩⟩, ⟨.polynomial 54, [18, 10, 63], ⟨13, true, (45757/125000)⟩⟩, ⟨.polynomial 55, [79, 11, 30], ⟨14, true, (200607/500000)⟩⟩, ⟨.polynomial 56, [79, 30, 10], ⟨48, true, (179109/500000)⟩⟩, ⟨.polynomial 57, [13, 76, 12], ⟨17, true, (161663/500000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (161663/500000)⟩, ⟨48, true, (179109/500000)⟩, ⟨14, true, (200607/500000)⟩, ⟨13, true, (45757/125000)⟩, ⟨34, true, (385397/1000000)⟩, ⟨24, true, (78567/250000)⟩, ⟨249, true, (363073/500000)⟩, ⟨124, true, (21969/31250)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 58, [9, 73, 68], ⟨235, true, (320587/1000000)⟩⟩, ⟨.polynomial 59, [22, 16, 68], ⟨123, true, (84811/250000)⟩⟩, ⟨.polynomial 60, [76, 74, 21], ⟨259, true, (353479/1000000)⟩⟩, ⟨.polynomial 67, [18, 37, 16], ⟨127, true, (75671/250000)⟩⟩, ⟨.polynomial 61, [72, 70, 21], ⟨359, true, (334383/1000000)⟩⟩, ⟨.polynomial 62, [68, 17, 66], ⟨468, true, (155747/500000)⟩⟩, ⟨.polynomial 5, [92, 85, 91, 44, 65], ⟨28, true, (52449/500000)⟩⟩, ⟨.polynomial 6, [11, 87, 15, 89, 64], ⟨36, true, (3649/25000)⟩⟩]
def state28 : List Endpoint := [⟨36, true, (3649/25000)⟩, ⟨28, true, (52449/500000)⟩, ⟨468, true, (155747/500000)⟩, ⟨359, true, (334383/1000000)⟩, ⟨127, true, (75671/250000)⟩, ⟨259, true, (353479/1000000)⟩, ⟨123, true, (84811/250000)⟩, ⟨235, true, (320587/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 7, [90, 87, 9, 88, 65], ⟨68, true, (7091/50000)⟩⟩, ⟨.polynomial 8, [7, 35, 85, 16, 53], ⟨234, true, (135477/1000000)⟩⟩, ⟨.polynomial 9, [17, 82, 38, 47, 56], ⟨126, true, (53117/500000)⟩⟩, ⟨.polynomial 10, [97, 47, 19, 87, 62], ⟨38, true, (19647/200000)⟩⟩, ⟨.polynomial 11, [10, 82, 88, 83, 64], ⟨138, true, (342/3125)⟩⟩, ⟨.polynomial 63, [88, 33, 19, 76, 29], ⟨479, true, (20043/125000)⟩⟩, ⟨.polynomial 13, [98, 49, 92, 21, 70], ⟨129, true, (99399/1000000)⟩⟩, ⟨.polynomial 14, [18, 77, 93, 84, 69], ⟨139, true, (56609/500000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (56609/500000)⟩, ⟨129, true, (99399/1000000)⟩, ⟨479, true, (20043/125000)⟩, ⟨138, true, (342/3125)⟩, ⟨38, true, (19647/200000)⟩, ⟨126, true, (53117/500000)⟩, ⟨234, true, (135477/1000000)⟩, ⟨68, true, (7091/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [4, 81, 95, 86, 71], ⟨358, true, (97847/1000000)⟩⟩, ⟨.polynomial 19, [23, 79, 2, 81, 62], ⟨149, true, (101961/1000000)⟩⟩, ⟨.polynomial 68, [7, 99, 31, 23, 14, 100, 74], ⟨267, true, (46779/500000)⟩⟩, ⟨.polynomial 20, [43, 9, 85, 26, 3, 94, 65], ⟨137, true, (102053/1000000)⟩⟩, ⟨.polynomial 21, [91, 92, 87, 26, 47, 5, 69], ⟨146, true, (45429/250000)⟩⟩, ⟨.polynomial 23, [98, 4, 82, 29, 12, 89, 61], ⟨78, true, (69887/500000)⟩⟩, ⟨.polynomial 24, [52, 89, 102, 93, 104, 91, 80], ⟨456, true, (17397/100000)⟩⟩, ⟨.polynomial 25, [103, 3, 100, 92, 52, 90, 81], ⟨567, true, (14871/125000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (14871/125000)⟩, ⟨456, true, (17397/100000)⟩, ⟨78, true, (69887/500000)⟩, ⟨146, true, (45429/250000)⟩, ⟨137, true, (102053/1000000)⟩, ⟨267, true, (46779/500000)⟩, ⟨149, true, (101961/1000000)⟩, ⟨358, true, (97847/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [54, 42, 89, 34, 25, 92, 77], ⟨347, true, (97589/1000000)⟩⟩, ⟨.polynomial 29, [33, 86, 8, 102, 13, 1, 78], ⟨367, true, (97727/1000000)⟩⟩, ⟨.polynomial 66, [31, 51, 28, 98, 110, 46, 74], ⟨69, true, (101007/1000000)⟩⟩, ⟨.polynomial 33, [37, 108, 2], ⟨34, true, (96437/250000)⟩⟩, ⟨.polynomial 34, [110, 108, 5], ⟨45, true, (35997/100000)⟩⟩, ⟨.polynomial 35, [111, 43, 8], ⟨14, true, (100471/250000)⟩⟩, ⟨.polynomial 38, [110, 107, 6], ⟨57, true, (38121/125000)⟩⟩, ⟨.polynomial 39, [108, 4, 54], ⟨79, true, (320303/1000000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (320303/1000000)⟩, ⟨57, true, (38121/125000)⟩, ⟨14, true, (100471/250000)⟩, ⟨45, true, (35997/100000)⟩, ⟨34, true, (96437/250000)⟩, ⟨69, true, (101007/1000000)⟩, ⟨367, true, (97727/1000000)⟩, ⟨347, true, (97589/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨79, true, (320303/1000000)⟩, ⟨57, true, (38121/125000)⟩, ⟨14, true, (100471/250000)⟩, ⟨45, true, (35997/100000)⟩, ⟨34, true, (96437/250000)⟩, ⟨367, true, (97727/1000000)⟩, ⟨347, true, (97589/1000000)⟩, ⟨567, true, (14871/125000)⟩, ⟨456, true, (17397/100000)⟩, ⟨78, true, (69887/500000)⟩, ⟨146, true, (45429/250000)⟩, ⟨267, true, (46779/500000)⟩, ⟨149, true, (101961/1000000)⟩, ⟨358, true, (97847/1000000)⟩, ⟨139, true, (56609/500000)⟩, ⟨129, true, (99399/1000000)⟩, ⟨479, true, (20043/125000)⟩, ⟨138, true, (342/3125)⟩, ⟨38, true, (19647/200000)⟩, ⟨126, true, (53117/500000)⟩, ⟨36, true, (3649/25000)⟩, ⟨28, true, (52449/500000)⟩, ⟨468, true, (155747/500000)⟩, ⟨359, true, (334383/1000000)⟩, ⟨259, true, (353479/1000000)⟩, ⟨235, true, (320587/1000000)⟩, ⟨17, true, (161663/500000)⟩, ⟨24, true, (78567/250000)⟩, ⟨249, true, (363073/500000)⟩, ⟨124, true, (21969/31250)⟩, ⟨35, true, (139507/200000)⟩, ⟨237, true, (134587/1000000)⟩, ⟨37, true, (195159/1000000)⟩, ⟨27, true, (32067/250000)⟩, ⟨167, true, (51579/500000)⟩, ⟨16, true, (1987/15625)⟩, ⟨246, false, (138543/250000)⟩, ⟨236, true, (5601/40000)⟩, ⟨679, true, (15787/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 31, 32, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 53, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [37, 19, 67], ⟨123, true, (339259/1000000)⟩⟩, ⟨.polynomial 69, [76, 12, 64], ⟨246, true, (139779/500000)⟩⟩, ⟨.polynomial 43, [21, 13, 36], ⟨127, true, (6059/20000)⟩⟩, ⟨.polynomial 70, [14, 75, 41], ⟨279, true, (156427/500000)⟩⟩, ⟨.polynomial 44, [10, 9, 67], ⟨346, true, (72079/250000)⟩⟩, ⟨.polynomial 45, [11, 71, 21], ⟨349, true, (350933/1000000)⟩⟩, ⟨.polynomial 46, [74, 11, 13], ⟨356, true, (61939/200000)⟩⟩, ⟨.polynomial 48, [29, 43], ⟨248, true, (142753/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (142753/1000000)⟩, ⟨356, true, (61939/200000)⟩, ⟨349, true, (350933/1000000)⟩, ⟨346, true, (72079/250000)⟩, ⟨279, true, (156427/500000)⟩, ⟨127, true, (6059/20000)⟩, ⟨246, true, (139779/500000)⟩, ⟨123, true, (339259/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 83, 89, 41, 10, 37], ⟨147, true, (3723/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 2, 89, 29, 87, 23, 71], ⟨169, true, (19029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [69, 78, 11, 42, 89, 23], ⟨578, true, (107681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 79, 12, 43, 89, 25, 73], ⟨179, true, (50017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 79, 47, 32, 12, 78, 0], ⟨679, true, (25317/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 21, 93, 95, 17, 43], ⟨36, true, (146007/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [55, 48, 91, 49, 100, 13, 45], ⟨236, true, (140783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 82, 34, 0, 43, 9, 27], ⟨469, true, (229991/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (229991/1000000)⟩, ⟨236, true, (140783/1000000)⟩, ⟨36, true, (146007/1000000)⟩, ⟨679, true, (25317/200000)⟩, ⟨179, true, (50017/500000)⟩, ⟨578, true, (107681/1000000)⟩, ⟨169, true, (19029/200000)⟩, ⟨147, true, (3723/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 83, 35, 1, 40, 39, 78], ⟨569, true, (84279/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 8, 14, 92, 93, 87, 34], ⟨378, true, (11843/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [54, 81, 29, 93, 46, 2], ⟨479, true, (20057/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [55, 82, 30, 94, 43, 83, 2], ⟨579, true, (149393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [66, 4, 92, 18, 66], ⟨246, false, (17297/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [67, 5, 93, 19, 50, 36], ⟨126, true, (21259/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [68, 6, 94, 20, 69, 64], ⟨468, false, (1533/2500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 4, 19, 98, 69], ⟨279, false, (623039/1000000)⟩⟩]
def state34 : List Endpoint := [⟨279, false, (623039/1000000)⟩, ⟨468, false, (1533/2500)⟩, ⟨126, true, (21259/200000)⟩, ⟨246, false, (17297/31250)⟩, ⟨579, true, (149393/1000000)⟩, ⟨479, true, (20057/125000)⟩, ⟨378, true, (11843/125000)⟩, ⟨569, true, (84279/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 11, 96, 35, 108, 50, 102], ⟨16, true, (6369/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 6, 91, 31, 92, 35, 15], ⟨167, true, (103237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 33, 31, 94, 96, 91, 48], ⟨478, true, (62793/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [4, 88, 0, 90, 54, 110, 48], ⟨27, true, (64181/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [67, 89, 17, 35, 58, 14, 46], ⟨37, true, (24403/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [68, 90, 18, 36, 54, 14, 105], ⟨237, true, (134917/1000000)⟩⟩, ⟨.polynomial 49, [107, 35], ⟨35, true, (697577/1000000)⟩⟩, ⟨.polynomial 50, [94, 5], ⟨124, true, (703087/1000000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (703087/1000000)⟩, ⟨35, true, (697577/1000000)⟩, ⟨237, true, (134917/1000000)⟩, ⟨37, true, (24403/125000)⟩, ⟨27, true, (64181/500000)⟩, ⟨478, true, (62793/500000)⟩, ⟨167, true, (103237/1000000)⟩, ⟨16, true, (6369/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨124, true, (703087/1000000)⟩, ⟨35, true, (697577/1000000)⟩, ⟨237, true, (134917/1000000)⟩, ⟨37, true, (24403/125000)⟩, ⟨27, true, (64181/500000)⟩, ⟨478, true, (62793/500000)⟩, ⟨167, true, (103237/1000000)⟩, ⟨16, true, (6369/50000)⟩, ⟨126, true, (21259/200000)⟩, ⟨246, false, (17297/31250)⟩, ⟨579, true, (149393/1000000)⟩, ⟨378, true, (11843/125000)⟩, ⟨569, true, (84279/500000)⟩, ⟨469, true, (229991/1000000)⟩, ⟨236, true, (140783/1000000)⟩, ⟨36, true, (146007/1000000)⟩, ⟨679, true, (25317/200000)⟩, ⟨179, true, (50017/500000)⟩, ⟨169, true, (19029/200000)⟩, ⟨248, true, (142753/1000000)⟩, ⟨346, true, (72079/250000)⟩, ⟨246, true, (139779/500000)⟩, ⟨57, true, (38121/125000)⟩, ⟨45, true, (35997/100000)⟩, ⟨347, true, (97589/1000000)⟩, ⟨78, true, (69887/500000)⟩, ⟨146, true, (45429/250000)⟩, ⟨267, true, (46779/500000)⟩, ⟨149, true, (101961/1000000)⟩, ⟨358, true, (97847/1000000)⟩, ⟨129, true, (99399/1000000)⟩, ⟨38, true, (19647/200000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 30, 33, 35, 38, 41, 42, 43, 44, 45, 47, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [56, 16], ⟨249, true, (145287/200000)⟩⟩, ⟨.polynomial 52, [5, 75, 69], ⟨24, true, (157181/500000)⟩⟩, ⟨.polynomial 53, [5, 76, 26], ⟨34, true, (385813/1000000)⟩⟩, ⟨.polynomial 54, [18, 10, 63], ⟨13, true, (366387/1000000)⟩⟩, ⟨.polynomial 55, [79, 11, 30], ⟨14, true, (25131/62500)⟩⟩, ⟨.polynomial 56, [79, 30, 10], ⟨48, true, (8959/25000)⟩⟩, ⟨.polynomial 57, [13, 76, 12], ⟨17, true, (323617/1000000)⟩⟩, ⟨.polynomial 58, [9, 73, 68], ⟨235, true, (320917/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (320917/1000000)⟩, ⟨17, true, (323617/1000000)⟩, ⟨48, true, (8959/25000)⟩, ⟨14, true, (25131/62500)⟩, ⟨13, true, (366387/1000000)⟩, ⟨34, true, (385813/1000000)⟩, ⟨24, true, (157181/500000)⟩, ⟨249, true, (145287/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [22, 16, 68], ⟨123, true, (170039/500000)⟩⟩, ⟨.polynomial 60, [76, 74, 21], ⟨259, true, (177279/500000)⟩⟩, ⟨.polynomial 67, [18, 37, 16], ⟨127, true, (30309/100000)⟩⟩, ⟨.polynomial 61, [72, 70, 21], ⟨359, true, (335393/1000000)⟩⟩, ⟨.polynomial 62, [68, 17, 66], ⟨468, true, (155793/500000)⟩⟩, ⟨.polynomial 5, [92, 85, 91, 44, 65], ⟨28, true, (52453/500000)⟩⟩, ⟨.polynomial 6, [11, 87, 15, 89, 64], ⟨36, true, (73011/500000)⟩⟩, ⟨.polynomial 7, [90, 87, 9, 88, 65], ⟨68, true, (141839/1000000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (141839/1000000)⟩, ⟨36, true, (73011/500000)⟩, ⟨28, true, (52453/500000)⟩, ⟨468, true, (155793/500000)⟩, ⟨359, true, (335393/1000000)⟩, ⟨127, true, (30309/100000)⟩, ⟨259, true, (177279/500000)⟩, ⟨123, true, (170039/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 8, [7, 35, 85, 16, 53], ⟨234, true, (34023/250000)⟩⟩, ⟨.polynomial 9, [17, 82, 38, 47, 56], ⟨126, true, (1661/15625)⟩⟩, ⟨.polynomial 10, [97, 47, 19, 87, 62], ⟨38, true, (98241/1000000)⟩⟩, ⟨.polynomial 11, [10, 82, 88, 83, 64], ⟨138, true, (109557/1000000)⟩⟩, ⟨.polynomial 63, [88, 33, 19, 76, 29], ⟨479, true, (160699/1000000)⟩⟩, ⟨.polynomial 13, [98, 49, 92, 21, 70], ⟨129, true, (99429/1000000)⟩⟩, ⟨.polynomial 14, [18, 77, 93, 84, 69], ⟨139, true, (22653/200000)⟩⟩, ⟨.polynomial 18, [4, 81, 95, 86, 71], ⟨358, true, (12231/125000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (12231/125000)⟩, ⟨139, true, (22653/200000)⟩, ⟨129, true, (99429/1000000)⟩, ⟨479, true, (160699/1000000)⟩, ⟨138, true, (109557/1000000)⟩, ⟨38, true, (98241/1000000)⟩, ⟨126, true, (1661/15625)⟩, ⟨234, true, (34023/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 19, [23, 79, 2, 81, 62], ⟨149, true, (51/500)⟩⟩, ⟨.polynomial 68, [7, 99, 31, 23, 14, 100, 74], ⟨267, true, (93663/1000000)⟩⟩, ⟨.polynomial 20, [43, 9, 85, 26, 3, 94, 65], ⟨137, true, (2043/20000)⟩⟩, ⟨.polynomial 21, [91, 92, 87, 26, 47, 5, 69], ⟨146, true, (36363/200000)⟩⟩, ⟨.polynomial 23, [98, 4, 82, 29, 12, 89, 61], ⟨78, true, (139783/1000000)⟩⟩, ⟨.polynomial 24, [52, 89, 102, 93, 104, 91, 80], ⟨456, true, (86999/500000)⟩⟩, ⟨.polynomial 25, [103, 3, 100, 92, 52, 90, 81], ⟨567, true, (29751/250000)⟩⟩, ⟨.polynomial 65, [54, 42, 89, 34, 25, 92, 77], ⟨347, true, (6103/62500)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (6103/62500)⟩, ⟨567, true, (29751/250000)⟩, ⟨456, true, (86999/500000)⟩, ⟨78, true, (139783/1000000)⟩, ⟨146, true, (36363/200000)⟩, ⟨137, true, (2043/20000)⟩, ⟨267, true, (93663/1000000)⟩, ⟨149, true, (51/500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 29, [33, 86, 8, 102, 13, 1, 78], ⟨367, true, (12217/125000)⟩⟩, ⟨.polynomial 66, [31, 51, 28, 98, 110, 46, 74], ⟨69, true, (101191/1000000)⟩⟩, ⟨.polynomial 33, [37, 108, 2], ⟨34, true, (24117/62500)⟩⟩, ⟨.polynomial 34, [110, 108, 5], ⟨45, true, (179999/500000)⟩⟩, ⟨.polynomial 35, [111, 43, 8], ⟨14, true, (80439/200000)⟩⟩, ⟨.polynomial 38, [110, 107, 6], ⟨57, true, (76251/250000)⟩⟩, ⟨.polynomial 39, [108, 4, 54], ⟨79, true, (40097/125000)⟩⟩, ⟨.polynomial 40, [53, 21, 99], ⟨123, true, (340087/1000000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (340087/1000000)⟩, ⟨79, true, (40097/125000)⟩, ⟨57, true, (76251/250000)⟩, ⟨14, true, (80439/200000)⟩, ⟨45, true, (179999/500000)⟩, ⟨34, true, (24117/62500)⟩, ⟨69, true, (101191/1000000)⟩, ⟨367, true, (12217/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨123, true, (340087/1000000)⟩, ⟨79, true, (40097/125000)⟩, ⟨57, true, (76251/250000)⟩, ⟨14, true, (80439/200000)⟩, ⟨45, true, (179999/500000)⟩, ⟨34, true, (24117/62500)⟩, ⟨367, true, (12217/125000)⟩, ⟨347, true, (6103/62500)⟩, ⟨567, true, (29751/250000)⟩, ⟨456, true, (86999/500000)⟩, ⟨78, true, (139783/1000000)⟩, ⟨146, true, (36363/200000)⟩, ⟨267, true, (93663/1000000)⟩, ⟨149, true, (51/500)⟩, ⟨358, true, (12231/125000)⟩, ⟨139, true, (22653/200000)⟩, ⟨129, true, (99429/1000000)⟩, ⟨479, true, (160699/1000000)⟩, ⟨138, true, (109557/1000000)⟩, ⟨38, true, (98241/1000000)⟩, ⟨126, true, (1661/15625)⟩, ⟨36, true, (73011/500000)⟩, ⟨28, true, (52453/500000)⟩, ⟨468, true, (155793/500000)⟩, ⟨359, true, (335393/1000000)⟩, ⟨259, true, (177279/500000)⟩, ⟨235, true, (320917/1000000)⟩, ⟨17, true, (323617/1000000)⟩, ⟨24, true, (157181/500000)⟩, ⟨249, true, (145287/200000)⟩, ⟨124, true, (703087/1000000)⟩, ⟨35, true, (697577/1000000)⟩, ⟨237, true, (134917/1000000)⟩, ⟨37, true, (24403/125000)⟩, ⟨27, true, (64181/500000)⟩, ⟨167, true, (103237/1000000)⟩, ⟨16, true, (6369/50000)⟩, ⟨246, false, (17297/31250)⟩, ⟨679, true, (25317/200000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 30, 32, 33, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [74, 12, 62], ⟨246, true, (279663/1000000)⟩⟩, ⟨.polynomial 43, [21, 13, 36], ⟨127, true, (75801/250000)⟩⟩, ⟨.polynomial 70, [14, 73, 40], ⟨279, true, (9789/31250)⟩⟩, ⟨.polynomial 44, [10, 9, 65], ⟨346, true, (4506/15625)⟩⟩, ⟨.polynomial 45, [11, 69, 21], ⟨349, true, (351347/1000000)⟩⟩, ⟨.polynomial 46, [72, 11, 13], ⟨356, true, (15487/50000)⟩⟩, ⟨.polynomial 48, [29, 43], ⟨248, true, (142999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [66, 81, 87, 41, 10, 37], ⟨147, true, (37243/250000)⟩⟩]
def state41 : List Endpoint := [⟨147, true, (37243/250000)⟩, ⟨248, true, (142999/1000000)⟩, ⟨356, true, (15487/50000)⟩, ⟨349, true, (351347/1000000)⟩, ⟨346, true, (4506/15625)⟩, ⟨279, true, (9789/31250)⟩, ⟨127, true, (75801/250000)⟩, ⟨246, true, (279663/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 2, 87, 29, 85, 23, 69], ⟨169, true, (1903/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [67, 76, 11, 42, 87, 23], ⟨578, true, (21537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 77, 12, 43, 87, 25, 71], ⟨179, true, (100051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 77, 47, 32, 12, 76, 0], ⟨679, true, (1979/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 21, 91, 93, 17, 43], ⟨36, true, (14603/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [54, 48, 89, 49, 98, 13, 45], ⟨236, true, (141/1000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 80, 34, 0, 43, 9, 27], ⟨469, true, (28769/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 81, 35, 1, 40, 39, 76], ⟨569, true, (84449/500000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (84449/500000)⟩, ⟨469, true, (28769/125000)⟩, ⟨236, true, (141/1000)⟩, ⟨36, true, (14603/100000)⟩, ⟨679, true, (1979/15625)⟩, ⟨179, true, (100051/1000000)⟩, ⟨578, true, (21537/200000)⟩, ⟨169, true, (1903/20000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 8, 14, 90, 91, 85, 34], ⟨378, true, (23689/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [54, 79, 29, 91, 46, 2], ⟨479, true, (80363/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [55, 80, 30, 92, 43, 81, 2], ⟨579, true, (149699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [65, 4, 90, 18, 65], ⟨246, false, (553343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 5, 91, 19, 50, 36], ⟨126, true, (4253/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [67, 6, 92, 20, 68, 63], ⟨468, false, (306597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [68, 4, 19, 96, 68], ⟨279, false, (622769/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 11, 94, 35, 106, 50, 100], ⟨16, true, (63719/500000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (63719/500000)⟩, ⟨279, false, (622769/1000000)⟩, ⟨468, false, (306597/500000)⟩, ⟨126, true, (4253/40000)⟩, ⟨246, false, (553343/1000000)⟩, ⟨579, true, (149699/1000000)⟩, ⟨479, true, (80363/500000)⟩, ⟨378, true, (23689/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 6, 89, 31, 90, 35, 15], ⟨167, true, (103249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [65, 33, 31, 92, 94, 89, 48], ⟨478, true, (125599/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [4, 86, 0, 88, 54, 108, 48], ⟨27, true, (64189/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [66, 87, 17, 35, 58, 14, 46], ⟨37, true, (195239/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [67, 88, 18, 36, 54, 14, 103], ⟨237, true, (135003/1000000)⟩⟩, ⟨.polynomial 49, [105, 35], ⟨35, true, (348793/500000)⟩⟩, ⟨.polynomial 50, [92, 5], ⟨124, true, (703099/1000000)⟩⟩, ⟨.polynomial 51, [93, 19], ⟨249, true, (363253/500000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (363253/500000)⟩, ⟨124, true, (703099/1000000)⟩, ⟨35, true, (348793/500000)⟩, ⟨237, true, (135003/1000000)⟩, ⟨37, true, (195239/1000000)⟩, ⟨27, true, (64189/500000)⟩, ⟨478, true, (125599/1000000)⟩, ⟨167, true, (103249/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨249, true, (363253/500000)⟩, ⟨124, true, (703099/1000000)⟩, ⟨35, true, (348793/500000)⟩, ⟨237, true, (135003/1000000)⟩, ⟨37, true, (195239/1000000)⟩, ⟨27, true, (64189/500000)⟩, ⟨478, true, (125599/1000000)⟩, ⟨167, true, (103249/1000000)⟩, ⟨16, true, (63719/500000)⟩, ⟨126, true, (4253/40000)⟩, ⟨246, false, (553343/1000000)⟩, ⟨579, true, (149699/1000000)⟩, ⟨378, true, (23689/250000)⟩, ⟨569, true, (84449/500000)⟩, ⟨469, true, (28769/125000)⟩, ⟨236, true, (141/1000)⟩, ⟨36, true, (14603/100000)⟩, ⟨679, true, (1979/15625)⟩, ⟨179, true, (100051/1000000)⟩, ⟨169, true, (1903/20000)⟩, ⟨248, true, (142999/1000000)⟩, ⟨346, true, (4506/15625)⟩, ⟨246, true, (279663/1000000)⟩, ⟨57, true, (76251/250000)⟩, ⟨45, true, (179999/500000)⟩, ⟨347, true, (6103/62500)⟩, ⟨78, true, (139783/1000000)⟩, ⟨146, true, (36363/200000)⟩, ⟨267, true, (93663/1000000)⟩, ⟨149, true, (51/500)⟩, ⟨358, true, (12231/125000)⟩, ⟨129, true, (99429/1000000)⟩, ⟨38, true, (98241/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 31, 34, 36, 39, 42, 43, 44, 45, 46, 48, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 52, [5, 74, 68], ⟨24, true, (157189/500000)⟩⟩, ⟨.polynomial 53, [5, 75, 26], ⟨34, true, (385887/1000000)⟩⟩, ⟨.polynomial 54, [18, 10, 62], ⟨13, true, (91617/250000)⟩⟩, ⟨.polynomial 55, [78, 11, 30], ⟨14, true, (402253/1000000)⟩⟩, ⟨.polynomial 56, [78, 30, 10], ⟨48, true, (179191/500000)⟩⟩, ⟨.polynomial 57, [13, 75, 12], ⟨17, true, (323687/1000000)⟩⟩, ⟨.polynomial 58, [9, 72, 67], ⟨235, true, (321003/1000000)⟩⟩, ⟨.polynomial 59, [22, 16, 67], ⟨123, true, (13613/40000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (13613/40000)⟩, ⟨235, true, (321003/1000000)⟩, ⟨17, true, (323687/1000000)⟩, ⟨48, true, (179191/500000)⟩, ⟨14, true, (402253/1000000)⟩, ⟨13, true, (91617/250000)⟩, ⟨34, true, (385887/1000000)⟩, ⟨24, true, (157189/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [75, 73, 21], ⟨259, true, (177449/500000)⟩⟩, ⟨.polynomial 67, [18, 37, 16], ⟨127, true, (303237/1000000)⟩⟩, ⟨.polynomial 61, [71, 69, 21], ⟨359, true, (335699/1000000)⟩⟩, ⟨.polynomial 62, [67, 17, 65], ⟨468, true, (311599/1000000)⟩⟩, ⟨.polynomial 5, [91, 84, 90, 44, 64], ⟨28, true, (26227/250000)⟩⟩, ⟨.polynomial 6, [11, 86, 15, 88, 63], ⟨36, true, (146033/1000000)⟩⟩, ⟨.polynomial 7, [89, 86, 9, 87, 64], ⟨68, true, (70921/500000)⟩⟩, ⟨.polynomial 8, [7, 35, 84, 16, 53], ⟨234, true, (34059/250000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (34059/250000)⟩, ⟨68, true, (70921/500000)⟩, ⟨36, true, (146033/1000000)⟩, ⟨28, true, (26227/250000)⟩, ⟨468, true, (311599/1000000)⟩, ⟨359, true, (335699/1000000)⟩, ⟨127, true, (303237/1000000)⟩, ⟨259, true, (177449/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 9, [17, 81, 38, 47, 56], ⟨126, true, (53163/500000)⟩⟩, ⟨.polynomial 10, [96, 47, 19, 86, 62], ⟨38, true, (49121/500000)⟩⟩, ⟨.polynomial 11, [10, 81, 87, 82, 64], ⟨138, true, (13699/125000)⟩⟩, ⟨.polynomial 63, [87, 33, 19, 75, 29], ⟨479, true, (10049/62500)⟩⟩, ⟨.polynomial 13, [97, 49, 91, 21, 69], ⟨129, true, (24859/250000)⟩⟩, ⟨.polynomial 14, [18, 76, 92, 83, 69], ⟨139, true, (28319/250000)⟩⟩, ⟨.polynomial 19, [22, 77, 1, 79, 61], ⟨149, true, (10201/100000)⟩⟩, ⟨.polynomial 68, [6, 97, 30, 22, 13, 98, 72], ⟨267, true, (93691/1000000)⟩⟩]
def state47 : List Endpoint := [⟨267, true, (93691/1000000)⟩, ⟨149, true, (10201/100000)⟩, ⟨139, true, (28319/250000)⟩, ⟨129, true, (24859/250000)⟩, ⟨479, true, (10049/62500)⟩, ⟨138, true, (13699/125000)⟩, ⟨38, true, (49121/500000)⟩, ⟨126, true, (53163/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [42, 8, 83, 25, 2, 92, 64], ⟨137, true, (25543/250000)⟩⟩, ⟨.polynomial 21, [89, 90, 85, 25, 46, 4, 68], ⟨146, true, (45459/250000)⟩⟩, ⟨.polynomial 23, [96, 56, 80, 28, 11, 87, 60], ⟨78, true, (27957/200000)⟩⟩, ⟨.polynomial 24, [51, 87, 100, 91, 102, 89, 78], ⟨456, true, (174001/1000000)⟩⟩, ⟨.polynomial 25, [101, 3, 98, 90, 51, 88, 79], ⟨567, true, (29753/250000)⟩⟩, ⟨.polynomial 65, [53, 41, 87, 33, 24, 90, 76], ⟨347, true, (4883/50000)⟩⟩, ⟨.polynomial 29, [32, 84, 60, 100, 12, 1, 77], ⟨367, true, (48869/500000)⟩⟩, ⟨.polynomial 66, [30, 50, 27, 96, 108, 45, 73], ⟨69, true, (101229/1000000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (101229/1000000)⟩, ⟨367, true, (48869/500000)⟩, ⟨347, true, (4883/50000)⟩, ⟨567, true, (29753/250000)⟩, ⟨456, true, (174001/1000000)⟩, ⟨78, true, (27957/200000)⟩, ⟨146, true, (45459/250000)⟩, ⟨137, true, (25543/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨69, true, (101229/1000000)⟩, ⟨367, true, (48869/500000)⟩, ⟨347, true, (4883/50000)⟩, ⟨567, true, (29753/250000)⟩, ⟨456, true, (174001/1000000)⟩, ⟨78, true, (27957/200000)⟩, ⟨146, true, (45459/250000)⟩, ⟨267, true, (93691/1000000)⟩, ⟨149, true, (10201/100000)⟩, ⟨139, true, (28319/250000)⟩, ⟨129, true, (24859/250000)⟩, ⟨479, true, (10049/62500)⟩, ⟨138, true, (13699/125000)⟩, ⟨38, true, (49121/500000)⟩, ⟨126, true, (53163/500000)⟩, ⟨36, true, (146033/1000000)⟩, ⟨28, true, (26227/250000)⟩, ⟨468, true, (311599/1000000)⟩, ⟨359, true, (335699/1000000)⟩, ⟨259, true, (177449/500000)⟩, ⟨235, true, (321003/1000000)⟩, ⟨17, true, (323687/1000000)⟩, ⟨24, true, (157189/500000)⟩, ⟨249, true, (363253/500000)⟩, ⟨124, true, (703099/1000000)⟩, ⟨35, true, (348793/500000)⟩, ⟨237, true, (135003/1000000)⟩, ⟨37, true, (195239/1000000)⟩, ⟨27, true, (64189/500000)⟩, ⟨478, true, (125599/1000000)⟩, ⟨167, true, (103249/1000000)⟩, ⟨16, true, (63719/500000)⟩, ⟨246, false, (553343/1000000)⟩, ⟨236, true, (141/1000)⟩, ⟨679, true, (1979/15625)⟩, ⟨358, true, (12231/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 25, 26, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 47, 49, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 33, [27, 75, 2], ⟨34, true, (385899/1000000)⟩⟩, ⟨.polynomial 34, [77, 75, 5], ⟨45, true, (360001/1000000)⟩⟩, ⟨.polynomial 35, [78, 33, 8], ⟨14, true, (201137/500000)⟩⟩, ⟨.polynomial 37, [78, 8, 32], ⟨48, true, (22399/62500)⟩⟩, ⟨.polynomial 38, [78, 75, 7], ⟨57, true, (76253/250000)⟩⟩, ⟨.polynomial 39, [76, 5, 39], ⟨79, true, (64177/200000)⟩⟩, ⟨.polynomial 40, [39, 20, 67], ⟨123, true, (170163/500000)⟩⟩, ⟨.polynomial 69, [76, 14, 64], ⟨246, true, (279691/1000000)⟩⟩]
def state49 : List Endpoint := [⟨246, true, (279691/1000000)⟩, ⟨123, true, (170163/500000)⟩, ⟨79, true, (64177/200000)⟩, ⟨57, true, (76253/250000)⟩, ⟨48, true, (22399/62500)⟩, ⟨14, true, (201137/500000)⟩, ⟨45, true, (360001/1000000)⟩, ⟨34, true, (385899/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [22, 15, 38], ⟨127, true, (151633/500000)⟩⟩, ⟨.polynomial 70, [16, 75, 43], ⟨279, true, (313347/1000000)⟩⟩, ⟨.polynomial 44, [12, 11, 67], ⟨346, true, (144199/500000)⟩⟩, ⟨.polynomial 45, [13, 71, 22], ⟨349, true, (87861/250000)⟩⟩, ⟨.polynomial 46, [74, 13, 15], ⟨356, true, (1239/4000)⟩⟩, ⟨.polynomial 48, [30, 45], ⟨248, true, (71527/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 83, 89, 42, 11, 38], ⟨147, true, (29797/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 2, 89, 30, 87, 24, 71], ⟨169, true, (95151/1000000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (95151/1000000)⟩, ⟨147, true, (29797/200000)⟩, ⟨248, true, (71527/500000)⟩, ⟨356, true, (1239/4000)⟩, ⟨349, true, (87861/250000)⟩, ⟨346, true, (144199/500000)⟩, ⟨279, true, (313347/1000000)⟩, ⟨127, true, (151633/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [69, 78, 11, 43, 89, 51], ⟨578, true, (53843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 79, 12, 44, 89, 26, 73], ⟨179, true, (20011/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 79, 49, 33, 12, 78, 0], ⟨679, true, (7917/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 23, 93, 95, 18, 44], ⟨36, true, (73017/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [71, 24, 94, 96, 16, 93], ⟨68, true, (141843/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [59, 51, 92, 52, 100, 14, 47], ⟨236, true, (7053/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 83, 36, 0, 45, 10, 30], ⟨469, true, (230193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [70, 84, 37, 1, 42, 41, 79], ⟨569, true, (169003/1000000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (169003/1000000)⟩, ⟨469, true, (230193/1000000)⟩, ⟨236, true, (7053/50000)⟩, ⟨68, true, (141843/1000000)⟩, ⟨36, true, (73017/500000)⟩, ⟨679, true, (7917/62500)⟩, ⟨179, true, (20011/200000)⟩, ⟨578, true, (53843/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 9, 15, 93, 94, 88, 36], ⟨378, true, (2369/25000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [57, 82, 32, 94, 48, 2], ⟨479, true, (160791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [58, 83, 33, 95, 45, 84, 2], ⟨579, true, (14979/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [70, 4, 93, 19, 70], ⟨246, false, (276651/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [71, 5, 94, 20, 52, 38], ⟨126, true, (26583/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, false⟩, [72, 6, 95, 21, 73, 68], ⟨468, false, (76649/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [73, 4, 20, 99, 73], ⟨279, false, (38919/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 12, 97, 38, 109, 52, 103], ⟨16, true, (31863/250000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (31863/250000)⟩, ⟨279, false, (38919/62500)⟩, ⟨468, false, (76649/125000)⟩, ⟨126, true, (26583/250000)⟩, ⟨246, false, (276651/500000)⟩, ⟨579, true, (14979/100000)⟩, ⟨479, true, (160791/1000000)⟩, ⟨378, true, (2369/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨16, true, (31863/250000)⟩, ⟨468, false, (76649/125000)⟩, ⟨126, true, (26583/250000)⟩, ⟨246, false, (276651/500000)⟩, ⟨579, true, (14979/100000)⟩, ⟨479, true, (160791/1000000)⟩, ⟨378, true, (2369/25000)⟩, ⟨569, true, (169003/1000000)⟩, ⟨469, true, (230193/1000000)⟩, ⟨236, true, (7053/50000)⟩, ⟨68, true, (141843/1000000)⟩, ⟨36, true, (73017/500000)⟩, ⟨679, true, (7917/62500)⟩, ⟨179, true, (20011/200000)⟩, ⟨578, true, (53843/500000)⟩, ⟨169, true, (95151/1000000)⟩, ⟨248, true, (71527/500000)⟩, ⟨346, true, (144199/500000)⟩, ⟨57, true, (76253/250000)⟩, ⟨45, true, (360001/1000000)⟩, ⟨367, true, (48869/500000)⟩, ⟨347, true, (4883/50000)⟩, ⟨567, true, (29753/250000)⟩, ⟨78, true, (27957/200000)⟩, ⟨146, true, (45459/250000)⟩, ⟨267, true, (93691/1000000)⟩, ⟨149, true, (10201/100000)⟩, ⟨38, true, (49121/500000)⟩, ⟨28, true, (26227/250000)⟩, ⟨468, true, (311599/1000000)⟩, ⟨235, true, (321003/1000000)⟩, ⟨24, true, (157189/500000)⟩, ⟨35, true, (348793/500000)⟩, ⟨358, true, (12231/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 27, 30, 33, 34, 35, 37, 38, 39, 40, 45, 48, 49, 52, 54, 57, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 5, 56, 21, 57, 24, 15], ⟨167, true, (25813/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [36, 23, 21, 59, 61, 56, 30], ⟨478, true, (125601/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [3, 53, 0, 55, 33, 75, 30], ⟨27, true, (128381/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 54, 17, 25, 35, 14, 30], ⟨37, true, (195241/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [38, 55, 18, 26, 34, 13, 70], ⟨237, true, (67513/500000)⟩⟩, ⟨.polynomial 49, [72, 25], ⟨35, true, (174397/250000)⟩⟩, ⟨.polynomial 50, [59, 5], ⟨124, true, (351551/500000)⟩⟩, ⟨.polynomial 51, [60, 19], ⟨249, true, (363261/500000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (363261/500000)⟩, ⟨124, true, (351551/500000)⟩, ⟨35, true, (174397/250000)⟩, ⟨237, true, (67513/500000)⟩, ⟨37, true, (195241/1000000)⟩, ⟨27, true, (128381/1000000)⟩, ⟨478, true, (125601/1000000)⟩, ⟨167, true, (25813/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 52, [5, 79, 73], ⟨24, true, (314381/1000000)⟩⟩, ⟨.polynomial 53, [5, 80, 30], ⟨34, true, (385901/1000000)⟩⟩, ⟨.polynomial 54, [21, 10, 67], ⟨13, true, (183243/500000)⟩⟩, ⟨.polynomial 55, [83, 11, 35], ⟨14, true, (25143/62500)⟩⟩, ⟨.polynomial 56, [83, 35, 10], ⟨48, true, (179193/500000)⟩⟩, ⟨.polynomial 57, [13, 80, 12], ⟨17, true, (40463/125000)⟩⟩, ⟨.polynomial 58, [9, 77, 72], ⟨235, true, (160513/500000)⟩⟩, ⟨.polynomial 59, [24, 17, 72], ⟨123, true, (42549/125000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (42549/125000)⟩, ⟨235, true, (160513/500000)⟩, ⟨17, true, (40463/125000)⟩, ⟨48, true, (179193/500000)⟩, ⟨14, true, (25143/62500)⟩, ⟨13, true, (183243/500000)⟩, ⟨34, true, (385901/1000000)⟩, ⟨24, true, (314381/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [80, 78, 23], ⟨259, true, (355003/1000000)⟩⟩, ⟨.polynomial 67, [19, 42, 16], ⟨127, true, (12131/40000)⟩⟩, ⟨.polynomial 61, [76, 74, 22], ⟨359, true, (33579/100000)⟩⟩, ⟨.polynomial 62, [72, 17, 70], ⟨468, true, (311601/1000000)⟩⟩, ⟨.polynomial 6, [10, 90, 14, 92, 67], ⟨36, true, (29207/200000)⟩⟩, ⟨.polynomial 8, [5, 37, 87, 14, 59], ⟨234, true, (13627/100000)⟩⟩, ⟨.polynomial 63, [87, 30, 14, 75, 25], ⟨479, true, (80403/500000)⟩⟩, ⟨.polynomial 13, [97, 49, 91, 16, 69], ⟨129, true, (99437/1000000)⟩⟩]
def state55 : List Endpoint := [⟨129, true, (99437/1000000)⟩, ⟨479, true, (80403/500000)⟩, ⟨234, true, (13627/100000)⟩, ⟨36, true, (29207/200000)⟩, ⟨468, true, (311601/1000000)⟩, ⟨359, true, (33579/100000)⟩, ⟨127, true, (12131/40000)⟩, ⟨259, true, (355003/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 14, [13, 76, 92, 83, 69], ⟨139, true, (113279/1000000)⟩⟩, ⟨.polynomial 19, [17, 77, 1, 79, 64], ⟨149, true, (25503/250000)⟩⟩, ⟨.polynomial 68, [28, 97, 25, 17, 8, 98, 72], ⟨267, true, (46849/500000)⟩⟩, ⟨.polynomial 20, [40, 5, 83, 20, 2, 92, 67], ⟨137, true, (102177/1000000)⟩⟩, ⟨.polynomial 21, [89, 90, 85, 20, 45, 4, 70], ⟨146, true, (2273/12500)⟩⟩, ⟨.polynomial 25, [99, 1, 96, 88, 47, 86, 77], ⟨567, true, (59507/500000)⟩⟩, ⟨.polynomial 65, [49, 36, 85, 26, 17, 88, 74], ⟨347, true, (48831/500000)⟩⟩, ⟨.polynomial 29, [25, 82, 64, 98, 58, 1, 75], ⟨367, true, (97739/1000000)⟩⟩]
def state56 : List Endpoint := [⟨367, true, (97739/1000000)⟩, ⟨347, true, (48831/500000)⟩, ⟨567, true, (59507/500000)⟩, ⟨146, true, (2273/12500)⟩, ⟨137, true, (102177/1000000)⟩, ⟨267, true, (46849/500000)⟩, ⟨149, true, (25503/250000)⟩, ⟨139, true, (113279/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨367, true, (97739/1000000)⟩, ⟨347, true, (48831/500000)⟩, ⟨567, true, (59507/500000)⟩, ⟨146, true, (2273/12500)⟩, ⟨267, true, (46849/500000)⟩, ⟨149, true, (25503/250000)⟩, ⟨139, true, (113279/1000000)⟩, ⟨129, true, (99437/1000000)⟩, ⟨479, true, (80403/500000)⟩, ⟨36, true, (29207/200000)⟩, ⟨468, true, (311601/1000000)⟩, ⟨359, true, (33579/100000)⟩, ⟨259, true, (355003/1000000)⟩, ⟨123, true, (42549/125000)⟩, ⟨235, true, (160513/500000)⟩, ⟨17, true, (40463/125000)⟩, ⟨14, true, (25143/62500)⟩, ⟨24, true, (314381/1000000)⟩, ⟨249, true, (363261/500000)⟩, ⟨124, true, (351551/500000)⟩, ⟨35, true, (174397/250000)⟩, ⟨237, true, (67513/500000)⟩, ⟨37, true, (195241/1000000)⟩, ⟨167, true, (25813/250000)⟩, ⟨16, true, (31863/250000)⟩, ⟨126, true, (26583/250000)⟩, ⟨246, false, (276651/500000)⟩, ⟨469, true, (230193/1000000)⟩, ⟨68, true, (141843/1000000)⟩, ⟨679, true, (7917/62500)⟩, ⟨578, true, (53843/500000)⟩, ⟨169, true, (95151/1000000)⟩, ⟨78, true, (27957/200000)⟩, ⟨38, true, (49121/500000)⟩, ⟨358, true, (12231/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨17, false, (294981/500000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35, 40, 42, 44, 46, 47, 55, 59, 65, 66, 67, 68, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [17, 31, 16, 58, 69, 27, 40], ⟨69, true, (101237/1000000)⟩⟩, ⟨.polynomial 38, [67, 64, 3], ⟨57, true, (152507/500000)⟩⟩, ⟨.polynomial 39, [65, 1, 31], ⟨79, true, (320909/1000000)⟩⟩, ⟨.polynomial 69, [64, 7, 53], ⟨246, true, (139849/500000)⟩⟩, ⟨.polynomial 70, [8, 62, 33], ⟨279, true, (31337/100000)⟩⟩, ⟨.polynomial 45, [6, 58, 13], ⟨349, true, (87867/250000)⟩⟩, ⟨.polynomial 48, [16, 32], ⟨248, true, (143067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 62, 5, 29, 71, 13, 56], ⟨179, true, (12507/125000)⟩⟩]
def state57 : List Endpoint := [⟨179, true, (12507/125000)⟩, ⟨248, true, (143067/1000000)⟩, ⟨349, true, (87867/250000)⟩, ⟨279, true, (31337/100000)⟩, ⟨246, true, (139849/500000)⟩, ⟨79, true, (320909/1000000)⟩, ⟨57, true, (152507/500000)⟩, ⟨69, true, (101237/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 62, 32, 17, 5, 61, 0], ⟨679, true, (31669/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [46, 32, 72, 33, 79, 22, 30], ⟨236, true, (141077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 64, 35, 0, 28, 4, 15], ⟨469, true, (115101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 65, 36, 1, 23, 22, 60], ⟨569, true, (33807/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [38, 62, 16, 73, 30, 1], ⟨479, true, (160807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [39, 63, 17, 74, 25, 64, 1], ⟨579, true, (74909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [53, 3, 72, 10, 53], ⟨246, false, (553293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [54, 4, 73, 11, 34, 22], ⟨126, true, (106333/1000000)⟩⟩]
def state58 : List Endpoint := [⟨126, true, (106333/1000000)⟩, ⟨246, false, (553293/1000000)⟩, ⟨579, true, (74909/500000)⟩, ⟨479, true, (160807/1000000)⟩, ⟨569, true, (33807/200000)⟩, ⟨469, true, (115101/500000)⟩, ⟨236, true, (141077/1000000)⟩, ⟨679, true, (31669/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [55, 3, 11, 77, 55], ⟨279, false, (19459/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 75, 21, 86, 32, 81], ⟨16, true, (3983/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [54, 20, 18, 73, 75, 70, 28], ⟨478, true, (62801/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [54, 67, 49, 21, 39, 28, 52], ⟨37, true, (97621/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [55, 68, 50, 22, 34, 10, 82], ⟨237, true, (135033/1000000)⟩⟩, ⟨.polynomial 49, [84, 21], ⟨35, true, (697589/1000000)⟩⟩, ⟨.polynomial 51, [72, 13], ⟨249, true, (363263/500000)⟩⟩, ⟨.polynomial 53, [3, 90, 24], ⟨34, true, (24119/62500)⟩⟩]
def state59 : List Endpoint := [⟨34, true, (24119/62500)⟩, ⟨249, true, (363263/500000)⟩, ⟨35, true, (697589/1000000)⟩, ⟨237, true, (135033/1000000)⟩, ⟨37, true, (97621/500000)⟩, ⟨478, true, (62801/500000)⟩, ⟨16, true, (3983/31250)⟩, ⟨279, false, (19459/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨34, true, (24119/62500)⟩, ⟨249, true, (363263/500000)⟩, ⟨35, true, (697589/1000000)⟩, ⟨237, true, (135033/1000000)⟩, ⟨37, true, (97621/500000)⟩, ⟨478, true, (62801/500000)⟩, ⟨16, true, (3983/31250)⟩, ⟨126, true, (106333/1000000)⟩, ⟨246, false, (553293/1000000)⟩, ⟨579, true, (74909/500000)⟩, ⟨569, true, (33807/200000)⟩, ⟨469, true, (115101/500000)⟩, ⟨236, true, (141077/1000000)⟩, ⟨679, true, (31669/250000)⟩, ⟨179, true, (12507/125000)⟩, ⟨248, true, (143067/1000000)⟩, ⟨57, true, (152507/500000)⟩, ⟨146, true, (2273/12500)⟩, ⟨267, true, (46849/500000)⟩, ⟨139, true, (113279/1000000)⟩, ⟨24, true, (314381/1000000)⟩, ⟨124, true, (351551/500000)⟩, ⟨167, true, (25813/250000)⟩, ⟨68, true, (141843/1000000)⟩, ⟨169, true, (95151/1000000)⟩, ⟨78, true, (27957/200000)⟩, ⟨358, true, (12231/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 22, 27, 28, 30, 41, 43, 47, 52, 55, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 55, [57, 6, 17], ⟨14, true, (50287/125000)⟩⟩, ⟨.polynomial 56, [57, 26, 6], ⟨48, true, (358387/1000000)⟩⟩, ⟨.polynomial 57, [8, 54, 24], ⟨17, true, (80927/250000)⟩⟩, ⟨.polynomial 58, [6, 51, 48], ⟨235, true, (321033/1000000)⟩⟩, ⟨.polynomial 59, [16, 11, 48], ⟨123, true, (34041/100000)⟩⟩, ⟨.polynomial 60, [54, 52, 15], ⟨259, true, (71007/200000)⟩⟩, ⟨.polynomial 67, [13, 24, 28], ⟨127, true, (303283/1000000)⟩⟩, ⟨.polynomial 61, [52, 50, 16], ⟨359, true, (167909/500000)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (167909/500000)⟩, ⟨127, true, (303283/1000000)⟩, ⟨259, true, (71007/200000)⟩, ⟨123, true, (34041/100000)⟩, ⟨235, true, (321033/1000000)⟩, ⟨17, true, (80927/250000)⟩, ⟨48, true, (358387/1000000)⟩, ⟨14, true, (50287/125000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 62, [49, 13, 47], ⟨468, true, (155801/500000)⟩⟩, ⟨.polynomial 6, [9, 64, 11, 66, 44], ⟨36, true, (36509/250000)⟩⟩, ⟨.polynomial 8, [5, 25, 61, 31, 39], ⟨234, true, (68139/500000)⟩⟩, ⟨.polynomial 71, [10, 61, 67, 32, 49], ⟨147, true, (37247/250000)⟩⟩, ⟨.polynomial 63, [62, 23, 13, 53, 20], ⟨479, true, (160811/1000000)⟩⟩, ⟨.polynomial 68, [20, 69, 35, 33, 6, 70, 47], ⟨267, true, (93699/1000000)⟩⟩, ⟨.polynomial 20, [28, 3, 57, 35, 33, 64, 44], ⟨137, true, (51089/500000)⟩⟩, ⟨.polynomial 25, [70, 0, 67, 61, 31, 59, 51], ⟨567, true, (23803/200000)⟩⟩]
def state61 : List Endpoint := [⟨567, true, (23803/200000)⟩, ⟨137, true, (51089/500000)⟩, ⟨267, true, (93699/1000000)⟩, ⟨479, true, (160811/1000000)⟩, ⟨147, true, (37247/250000)⟩, ⟨234, true, (68139/500000)⟩, ⟨36, true, (36509/250000)⟩, ⟨468, true, (155801/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [36, 40, 15, 63, 74, 27, 47], ⟨69, true, (101239/1000000)⟩⟩, ⟨.polynomial 38, [72, 69, 1], ⟨57, true, (61003/200000)⟩⟩, ⟨.polynomial 39, [70, 1, 31], ⟨79, true, (64183/200000)⟩⟩, ⟨.polynomial 69, [69, 5, 60], ⟨246, true, (279699/1000000)⟩⟩, ⟨.polynomial 72, [70, 50, 7], ⟨279, false, (155671/250000)⟩⟩, ⟨.polynomial 48, [12, 29], ⟨248, true, (143071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [59, 67, 4, 26, 76, 48], ⟨578, true, (107687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [59, 67, 29, 13, 4, 66, 37], ⟨679, true, (126677/1000000)⟩⟩]
def state62 : List Endpoint := [⟨679, true, (126677/1000000)⟩, ⟨578, true, (107687/1000000)⟩, ⟨248, true, (143071/1000000)⟩, ⟨279, false, (155671/250000)⟩, ⟨246, true, (279699/1000000)⟩, ⟨79, true, (64183/200000)⟩, ⟨57, true, (61003/200000)⟩, ⟨69, true, (101239/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [52, 46, 76, 30, 83, 19, 27], ⟨236, true, (141081/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 69, 32, 0, 19, 17, 65], ⟨569, true, (42261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [34, 67, 12, 76, 20, 68, 0], ⟨579, true, (5993/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [6, 3, 74, 13, 85, 24, 80], ⟨16, true, (127457/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [55, 67, 5, 12, 24, 3, 79], ⟨237, true, (67517/500000)⟩⟩, ⟨.polynomial 51, [70, 5], ⟨249, true, (726527/1000000)⟩⟩, ⟨.polynomial 54, [20, 2, 74], ⟨13, true, (366493/1000000)⟩⟩, ⟨.polynomial 57, [3, 83, 53], ⟨17, true, (323709/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (323709/1000000)⟩, ⟨13, true, (366493/1000000)⟩, ⟨249, true, (726527/1000000)⟩, ⟨237, true, (67517/500000)⟩, ⟨16, true, (127457/1000000)⟩, ⟨579, true, (5993/40000)⟩, ⟨569, true, (42261/250000)⟩, ⟨236, true, (141081/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨17, true, (323709/1000000)⟩, ⟨13, true, (366493/1000000)⟩, ⟨249, true, (726527/1000000)⟩, ⟨237, true, (67517/500000)⟩, ⟨16, true, (127457/1000000)⟩, ⟨579, true, (5993/40000)⟩, ⟨569, true, (42261/250000)⟩, ⟨236, true, (141081/1000000)⟩, ⟨679, true, (126677/1000000)⟩, ⟨578, true, (107687/1000000)⟩, ⟨248, true, (143071/1000000)⟩, ⟨246, true, (279699/1000000)⟩, ⟨567, true, (23803/200000)⟩, ⟨267, true, (93699/1000000)⟩, ⟨147, true, (37247/250000)⟩, ⟨468, true, (155801/500000)⟩, ⟨48, true, (358387/1000000)⟩, ⟨35, true, (697589/1000000)⟩, ⟨478, true, (62801/500000)⟩, ⟨126, true, (106333/1000000)⟩, ⟨124, true, (351551/500000)⟩, ⟨167, true, (25813/250000)⟩, ⟨68, true, (141843/1000000)⟩, ⟨169, true, (95151/1000000)⟩, ⟨78, true, (27957/200000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 18, 20, 23, 30, 34, 37, 39, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 91] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 58, [3, 39, 36], ⟨235, true, (160517/500000)⟩⟩, ⟨.polynomial 59, [8, 20, 36], ⟨123, true, (170207/500000)⟩⟩, ⟨.polynomial 60, [42, 40, 8], ⟨259, true, (88761/250000)⟩⟩, ⟨.polynomial 73, [16, 41, 11], ⟨279, true, (9793/31250)⟩⟩, ⟨.polynomial 61, [40, 38, 9], ⟨359, true, (13433/40000)⟩⟩, ⟨.polynomial 8, [3, 15, 46, 25, 32], ⟨234, true, (136281/1000000)⟩⟩, ⟨.polynomial 14, [7, 38, 49, 43, 36], ⟨139, true, (354/3125)⟩⟩, ⟨.polynomial 74, [42, 9, 30, 1, 0, 18, 35], ⟨369, true, (128031/1000000)⟩⟩]
def state64 : List Endpoint := [⟨369, true, (128031/1000000)⟩, ⟨139, true, (354/3125)⟩, ⟨234, true, (136281/1000000)⟩, ⟨359, true, (13433/40000)⟩, ⟨279, true, (9793/31250)⟩, ⟨259, true, (88761/250000)⟩, ⟨123, true, (170207/500000)⟩, ⟨235, true, (160517/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [34, 29, 50, 12, 55, 6, 11], ⟨236, true, (70541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [38, 44, 28, 0, 6, 4, 41], ⟨569, true, (169047/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [35, 41, 19, 22, 9, 1, 51], ⟨237, true, (27007/200000)⟩⟩, ⟨.polynomial 59, [2, 30, 46], ⟨123, true, (68083/200000)⟩⟩, ⟨.polynomial 75, [3, 50, 4], ⟨239, true, (362113/1000000)⟩⟩, ⟨.polynomial 60, [53, 51, 3], ⟨259, true, (355047/1000000)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (355047/1000000)⟩, ⟨239, true, (362113/1000000)⟩, ⟨123, true, (68083/200000)⟩, ⟨237, true, (27007/200000)⟩, ⟨569, true, (169047/1000000)⟩, ⟨236, true, (70541/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-366493/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-358387/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-362113/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-68083/200000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-726527/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-355047/1000000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-127457/1000000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-141843/1000000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-27007/200000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-62801/500000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-323709/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-37247/250000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-27957/200000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-9793/31250),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-697589/1000000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-155801/500000),[])]
def factor25 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (366493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((366493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (358387/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((358387/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨239, true, (362113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((362113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (68083/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((68083/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (726527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((726527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (355047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((355047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (127457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((127457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (141843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((141843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (27007/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((27007/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (62801/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((62801/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (323709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((323709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (37247/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((37247/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (27957/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((27957/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (9793/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((9793/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨35, true, (697589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((697589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (155801/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((155801/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(112173/250000)), ((31/251),(30507/62500)), ((548179/1000000),(220/251)), ((50501/100000),(220/251)), ((50501/100000),(220/251)), ((541641/1000000),(220/251)), ((43301/200000),(119073/250000)), ((299103/1000000),(110777/200000)), ((115879/250000),(156699/200000)), ((265537/1000000),(83581/125000)), ((2961/4000),1), ((31/251),(478787/1000000)), ((31/251),(434711/1000000)), ((397501/500000),1)]

def box0 : Box := [((31/251),(458359/1000000)), ((31/251),(30507/62500)), ((529671/1000000),(220/251)), ((120473/250000),(220/251)), ((23343/55000),(220/251)), ((541641/1000000),(220/251)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((29577/40000),1), ((31/251),(129527/250000)), ((31/251),(434711/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(458359/1000000)⟩, ⟨0,5,true,(541641/1000000)⟩, ⟨1,3,true,(120473/250000)⟩, ⟨1,11,false,(129527/250000)⟩, ⟨2,10,true,(29577/40000)⟩, ⟨3,1,false,(257191/500000)⟩, ⟨4,1,false,(30507/62500)⟩, ⟨5,12,false,(434711/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(458359/1000000)), ((31/251),(30507/62500)), ((529671/1000000),(220/251)), ((120473/250000),(220/251)), ((59511/125000),(220/251)), ((541641/1000000),(220/251)), ((42317/250000),(6459/12500)), ((66337/250000),(300561/500000)), ((429899/1000000),(417291/500000)), ((44833/250000),(736399/1000000)), ((29577/40000),1), ((31/251),(129527/250000)), ((31/251),(434711/1000000)), ((397501/500000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(397501/500000)⟩, ⟨6,4,true,(59511/125000)⟩, ⟨7,6,true,(42317/250000)⟩, ⟨8,7,false,(300561/500000)⟩, ⟨9,7,true,(66337/250000)⟩, ⟨10,9,true,(44833/250000)⟩, ⟨11,8,false,(417291/500000)⟩, ⟨12,8,true,(429899/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(458359/1000000)), ((31/251),(30507/62500)), ((529671/1000000),(220/251)), ((120473/250000),(220/251)), ((59511/125000),(220/251)), ((541641/1000000),(220/251)), ((43301/200000),(6459/12500)), ((277169/1000000),(300561/500000)), ((436881/1000000),(156699/200000)), ((26329/100000),(346483/500000)), ((29577/40000),1), ((31/251),(129527/250000)), ((31/251),(434711/1000000)), ((397501/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(727507/1000000)⟩, ⟨14,9,true,(26329/100000)⟩, ⟨15,9,false,(44357/62500)⟩, ⟨16,7,true,(277169/1000000)⟩, ⟨17,6,true,(43301/200000)⟩, ⟨18,8,false,(156699/200000)⟩, ⟨19,8,true,(436881/1000000)⟩, ⟨20,9,false,(346483/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(458359/1000000)), ((31/251),(30507/62500)), ((34137/62500),(220/251)), ((120473/250000),(220/251)), ((120473/250000),(220/251)), ((541641/1000000),(220/251)), ((43301/200000),(493221/1000000)), ((280831/1000000),(110777/200000)), ((115879/250000),(156699/200000)), ((26329/100000),(346483/500000)), ((29577/40000),1), ((31/251),(478787/1000000)), ((31/251),(434711/1000000)), ((397501/500000),1)]
def cutGroup3 : List Cut := [⟨21,8,true,(115879/250000)⟩, ⟨22,4,true,(120473/250000)⟩, ⟨23,2,true,(34137/62500)⟩, ⟨2,11,false,(50221/100000)⟩, ⟨24,11,false,(478787/1000000)⟩, ⟨8,6,false,(493221/1000000)⟩, ⟨8,7,false,(110777/200000)⟩, ⟨25,7,true,(280831/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(455081/1000000)), ((31/251),(30507/62500)), ((548179/1000000),(220/251)), ((50501/100000),(220/251)), ((120473/250000),(220/251)), ((541641/1000000),(220/251)), ((43301/200000),(119073/250000)), ((147049/500000),(110777/200000)), ((115879/250000),(156699/200000)), ((132541/500000),(83581/125000)), ((2961/4000),1), ((31/251),(478787/1000000)), ((31/251),(434711/1000000)), ((397501/500000),1)]
def cutGroup4 : List Cut := [⟨26,9,true,(132541/500000)⟩, ⟨15,9,false,(83581/125000)⟩, ⟨16,0,false,(455081/1000000)⟩, ⟨16,7,true,(147049/500000)⟩, ⟨23,2,true,(548179/1000000)⟩, ⟨2,10,true,(2961/4000)⟩, ⟨24,3,true,(50501/100000)⟩, ⟨8,6,false,(119073/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨26,9,true,(265537/1000000)⟩, ⟨16,0,false,(112173/250000)⟩, ⟨16,7,true,(299103/1000000)⟩, ⟨22,4,true,(50501/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-744241011817/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((56342363/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((418750822019/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-16225733311/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((148218829/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1695090052009/15687500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1952858532223/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((10416058663/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-9595267687/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-855223553573/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((506034894801/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-14193732467777/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2777932814637667/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2597755510539/3921875000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1716414998749/2510000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨568, false, (41898273457/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨138, false, (165278325697123/251000000000000)⟩, ⟨356, false, (33131449/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2578661448039/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (855223553573/7843750000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6585192763/63001000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (8349225607429/25100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (41898273457/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((41898273457/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (165278325697123/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((165278325697123/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51915619201/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51915619201/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52125441647/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52125441647/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (1636485478811/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((1636485478811/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (1716414998749/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1716414998749/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2578661448039/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2578661448039/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (855223553573/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-855223553573/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6585192763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6585192763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (128095749/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-128095749/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (127893071/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-127893071/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (8349225607429/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8349225607429/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 68, 39], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [73, 70, 35], ⟨45, true, (11621/40000)⟩⟩, ⟨.polynomial 2, [11, 57, 52], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [84, 70, 82, 76, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [80, 73, 79, 76, 23], ⟨36, true, (139621/1000000)⟩⟩, ⟨.polynomial 5, [77, 72, 75, 74, 24], ⟨68, true, (66163/500000)⟩⟩, ⟨.polynomial 6, [63, 53, 62, 55, 13], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [88, 45, 82, 65, 19], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨68, true, (66163/500000)⟩, ⟨36, true, (139621/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨45, true, (11621/40000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 50, 66, 53, 10], ⟨234, true, (13921/125000)⟩⟩, ⟨.polynomial 8, [68, 51, 67, 54, 22], ⟨138, true, (111113/1000000)⟩⟩, ⟨.polynomial 9, [65, 38, 64, 40, 18], ⟨479, true, (143181/1000000)⟩⟩, ⟨.polynomial 10, [89, 42, 75, 68, 29], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [86, 38, 76, 53, 28], ⟨139, true, (111227/1000000)⟩⟩, ⟨.polynomial 12, [84, 63, 78, 68, 10], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [82, 49, 75, 53, 13], ⟨579, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [7, 48, 82, 57, 32], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (111227/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (143181/1000000)⟩, ⟨138, true, (111113/1000000)⟩, ⟨234, true, (13921/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [70, 42, 4, 48, 22], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 16, [76, 89, 54, 97, 10, 93, 35], ⟨236, true, (28631/250000)⟩⟩, ⟨.polynomial 17, [42, 9, 53, 75, 5, 73, 25], ⟨137, true, (48627/500000)⟩⟩, ⟨.polynomial 18, [64, 66, 56, 73, 63, 7, 29], ⟨146, true, (9233/50000)⟩⟩, ⟨.polynomial 19, [61, 67, 57, 71, 60, 8, 30], ⟨156, true, (2086/15625)⟩⟩, ⟨.polynomial 20, [84, 5, 44, 96, 15, 60, 24], ⟨78, true, (4069/31250)⟩⟩, ⟨.polynomial 21, [20, 59, 91, 67, 94, 63, 42], ⟨456, true, (3693/20000)⟩⟩, ⟨.polynomial 22, [92, 4, 86, 64, 91, 60, 43], ⟨567, true, (124931/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (124931/1000000)⟩, ⟨456, true, (3693/20000)⟩, ⟨78, true, (4069/31250)⟩, ⟨156, true, (2086/15625)⟩, ⟨146, true, (9233/50000)⟩, ⟨137, true, (48627/500000)⟩, ⟨236, true, (28631/250000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [77, 11, 71, 65, 75, 61, 35], ⟨569, true, (1269/10000)⟩⟩, ⟨.polynomial 24, [9, 91, 92, 62, 17, 4, 46], ⟨168, true, (9881/100000)⟩⟩, ⟨.polynomial 25, [101, 49, 10, 89, 18, 2, 41], ⟨367, true, (97859/1000000)⟩⟩, ⟨.polynomial 26, [10, 75, 15, 57, 81, 52, 36], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 27, [103, 51, 67, 22, 96, 64, 28], ⟨37, true, (154569/1000000)⟩⟩, ⟨.polynomial 28, [15, 100, 84], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [1, 101, 73], ⟨34, true, (340569/1000000)⟩⟩, ⟨.polynomial 30, [103, 100, 8], ⟨45, true, (7413/20000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (7413/20000)⟩, ⟨34, true, (340569/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨37, true, (154569/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (97859/1000000)⟩, ⟨168, true, (9881/100000)⟩, ⟨569, true, (1269/10000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [104, 98, 12], ⟨14, true, (18533/50000)⟩⟩, ⟨.polynomial 32, [104, 11, 60], ⟨48, true, (19763/62500)⟩⟩, ⟨.polynomial 33, [103, 97, 10], ⟨57, true, (310931/1000000)⟩⟩, ⟨.polynomial 34, [98, 97, 7], ⟨79, true, (140159/500000)⟩⟩, ⟨.polynomial 35, [18, 29, 73], ⟨123, true, (310763/1000000)⟩⟩, ⟨.polynomial 36, [90, 84, 12], ⟨259, true, (3129/10000)⟩⟩, ⟨.polynomial 37, [31, 86, 63], ⟨127, true, (289239/1000000)⟩⟩, ⟨.polynomial 38, [82, 12, 69], ⟨346, true, (283859/1000000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (283859/1000000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (3129/10000)⟩, ⟨123, true, (310763/1000000)⟩, ⟨79, true, (140159/500000)⟩, ⟨57, true, (310931/1000000)⟩, ⟨48, true, (19763/62500)⟩, ⟨14, true, (18533/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (283859/1000000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (3129/10000)⟩, ⟨123, true, (310763/1000000)⟩, ⟨79, true, (140159/500000)⟩, ⟨57, true, (310931/1000000)⟩, ⟨48, true, (19763/62500)⟩, ⟨14, true, (18533/50000)⟩, ⟨45, true, (7413/20000)⟩, ⟨34, true, (340569/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨37, true, (154569/1000000)⟩, ⟨367, true, (97859/1000000)⟩, ⟨168, true, (9881/100000)⟩, ⟨567, true, (124931/1000000)⟩, ⟨456, true, (3693/20000)⟩, ⟨78, true, (4069/31250)⟩, ⟨146, true, (9233/50000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (111227/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (143181/1000000)⟩, ⟨138, true, (111113/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (139621/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2578661448039/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 69, 70, 72, 73, 75, 77, 79, 81, 82, 83, 85, 86, 87, 88, 92, 93, 94, 95, 96, 97, 98, 100, 103, 104, 106, 107, 109, 111, 112, 115, 117, 118, 119, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [61, 56, 24], ⟨349, true, (329181/1000000)⟩⟩, ⟨.polynomial 40, [59, 13, 15], ⟨356, true, (31579/100000)⟩⟩, ⟨.polynomial 41, [60, 58, 22], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 42, [55, 38], ⟨248, true, (34187/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [53, 73, 83, 25, 11, 75], ⟨147, true, (150589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 3, 83, 33, 80, 27, 56], ⟨169, true, (94933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, false⟩, [54, 64, 11, 17, 53, 49], ⟨17, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [55, 65, 12, 18, 84, 26], ⟨578, true, (108301/1000000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (108301/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (94933/1000000)⟩, ⟨147, true, (150589/1000000)⟩, ⟨248, true, (34187/250000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨356, true, (31579/100000)⟩, ⟨349, true, (329181/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 66, 13, 19, 83, 30, 59], ⟨179, true, (19893/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 66, 85, 37, 13, 65, 0], ⟨679, true, (60381/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [56, 25, 88, 90, 19, 91], ⟨36, true, (140699/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 26, 89, 91, 17, 88], ⟨68, true, (68693/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [58, 27, 90, 92, 60, 75], ⟨356, false, (310647/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [59, 28, 91, 93, 55, 68], ⟨568, false, (625443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 27, 2, 90, 99, 17, 86], ⟨236, true, (132731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 72, 42, 0, 83, 14, 33], ⟨469, true, (54487/250000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (54487/250000)⟩, ⟨236, true, (132731/1000000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨68, true, (68693/500000)⟩, ⟨36, true, (140699/1000000)⟩, ⟨679, true, (60381/500000)⟩, ⟨179, true, (19893/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 73, 43, 1, 18, 13, 67], ⟨569, true, (2416/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 12, 18, 86, 89, 77, 42], ⟨378, true, (94921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [53, 71, 83, 87, 86, 2], ⟨479, true, (162601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 3, 83, 89, 102, 26, 94], ⟨16, true, (6123/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [54, 4, 84, 90, 91, 43], ⟨126, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 2, 77, 82, 78, 38, 15], ⟨167, true, (51781/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 36, 34, 80, 82, 77, 74], ⟨478, true, (120841/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [53, 73, 0, 76, 33, 105, 52], ⟨27, true, (125489/1000000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (125489/1000000)⟩, ⟨478, true, (120841/1000000)⟩, ⟨167, true, (51781/500000)⟩, ⟨126, true, (1634/15625)⟩, ⟨16, true, (6123/50000)⟩, ⟨479, true, (162601/1000000)⟩, ⟨378, true, (94921/1000000)⟩, ⟨569, true, (2416/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 74, 16, 38, 105, 13, 50], ⟨37, true, (193473/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [11, 75, 17, 39, 98, 10, 97], ⟨237, true, (7971/62500)⟩⟩, ⟨.polynomial 43, [100, 38], ⟨35, true, (697709/1000000)⟩⟩, ⟨.polynomial 44, [80, 5], ⟨124, true, (175853/250000)⟩⟩, ⟨.polynomial 45, [81, 18], ⟨249, true, (180153/250000)⟩⟩, ⟨.polynomial 46, [5, 108, 98], ⟨24, true, (311489/1000000)⟩⟩, ⟨.polynomial 47, [5, 109, 91], ⟨34, true, (379473/1000000)⟩⟩, ⟨.polynomial 48, [20, 11, 88], ⟨13, true, (356159/1000000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (356159/1000000)⟩, ⟨34, true, (379473/1000000)⟩, ⟨24, true, (311489/1000000)⟩, ⟨249, true, (180153/250000)⟩, ⟨124, true, (175853/250000)⟩, ⟨35, true, (697709/1000000)⟩, ⟨237, true, (7971/62500)⟩, ⟨37, true, (193473/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨13, true, (356159/1000000)⟩, ⟨34, true, (379473/1000000)⟩, ⟨24, true, (311489/1000000)⟩, ⟨249, true, (180153/250000)⟩, ⟨124, true, (175853/250000)⟩, ⟨35, true, (697709/1000000)⟩, ⟨237, true, (7971/62500)⟩, ⟨37, true, (193473/1000000)⟩, ⟨27, true, (125489/1000000)⟩, ⟨478, true, (120841/1000000)⟩, ⟨167, true, (51781/500000)⟩, ⟨126, true, (1634/15625)⟩, ⟨16, true, (6123/50000)⟩, ⟨378, true, (94921/1000000)⟩, ⟨569, true, (2416/15625)⟩, ⟨469, true, (54487/250000)⟩, ⟨236, true, (132731/1000000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨679, true, (60381/500000)⟩, ⟨179, true, (19893/200000)⟩, ⟨17, false, (294981/500000)⟩, ⟨169, true, (94933/1000000)⟩, ⟨248, true, (34187/250000)⟩, ⟨356, true, (31579/100000)⟩, ⟨346, true, (283859/1000000)⟩, ⟨57, true, (310931/1000000)⟩, ⟨45, true, (7413/20000)⟩, ⟨78, true, (4069/31250)⟩, ⟨146, true, (9233/50000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2578661448039/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 28, 30, 32, 37, 40, 48, 49, 50, 51, 55, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 101, 102, 104, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [77, 12, 29], ⟨14, true, (10003/25000)⟩⟩, ⟨.polynomial 50, [77, 29, 10], ⟨48, true, (344049/1000000)⟩⟩, ⟨.polynomial 51, [14, 74, 12], ⟨17, true, (159511/500000)⟩⟩, ⟨.polynomial 52, [9, 70, 64], ⟨235, true, (4899/15625)⟩⟩, ⟨.polynomial 53, [20, 15, 64], ⟨123, true, (330307/1000000)⟩⟩, ⟨.polynomial 54, [73, 70, 19], ⟨259, true, (21289/62500)⟩⟩, ⟨.polynomial 55, [17, 72, 16], ⟨127, true, (150569/500000)⟩⟩, ⟨.polynomial 56, [63, 16, 61], ⟨468, true, (306841/1000000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (306841/1000000)⟩, ⟨127, true, (150569/500000)⟩, ⟨259, true, (21289/62500)⟩, ⟨123, true, (330307/1000000)⟩, ⟨235, true, (4899/15625)⟩, ⟨17, true, (159511/500000)⟩, ⟨48, true, (344049/1000000)⟩, ⟨14, true, (10003/25000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [89, 82, 88, 41, 60], ⟨28, true, (1634/15625)⟩⟩, ⟨.polynomial 4, [10, 84, 14, 86, 59], ⟨36, true, (29299/200000)⟩⟩, ⟨.polynomial 5, [87, 84, 8, 85, 60], ⟨68, true, (141173/1000000)⟩⟩, ⟨.polynomial 57, [13, 43, 90, 14, 51], ⟨29, true, (111003/1000000)⟩⟩, ⟨.polynomial 58, [7, 35, 83, 16, 48], ⟨234, true, (133659/1000000)⟩⟩, ⟨.polynomial 6, [17, 78, 83, 45, 51], ⟨126, true, (4223/40000)⟩⟩, ⟨.polynomial 7, [95, 45, 19, 85, 57], ⟨38, true, (98241/1000000)⟩⟩, ⟨.polynomial 8, [10, 78, 86, 79, 59], ⟨138, true, (118343/1000000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (118343/1000000)⟩, ⟨38, true, (98241/1000000)⟩, ⟨126, true, (4223/40000)⟩, ⟨234, true, (133659/1000000)⟩, ⟨29, true, (111003/1000000)⟩, ⟨68, true, (141173/1000000)⟩, ⟨36, true, (29299/200000)⟩, ⟨28, true, (1634/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [20, 72, 85, 45, 55], ⟨147, true, (19793/125000)⟩⟩, ⟨.polynomial 9, [86, 32, 20, 73, 56], ⟨479, true, (83673/500000)⟩⟩, ⟨.polynomial 10, [97, 48, 91, 22, 67], ⟨129, true, (49473/500000)⟩⟩, ⟨.polynomial 11, [19, 74, 92, 81, 66], ⟨139, true, (122099/1000000)⟩⟩, ⟨.polynomial 14, [5, 78, 94, 83, 68], ⟨358, true, (12231/125000)⟩⟩, ⟨.polynomial 15, [24, 76, 2, 78, 58], ⟨149, true, (101221/1000000)⟩⟩, ⟨.polynomial 60, [8, 98, 32, 24, 15, 99, 71], ⟨267, true, (5817/62500)⟩⟩, ⟨.polynomial 17, [43, 10, 82, 27, 3, 92, 61], ⟨137, true, (51379/500000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (51379/500000)⟩, ⟨267, true, (5817/62500)⟩, ⟨149, true, (101221/1000000)⟩, ⟨358, true, (12231/125000)⟩, ⟨139, true, (122099/1000000)⟩, ⟨129, true, (49473/500000)⟩, ⟨479, true, (83673/500000)⟩, ⟨147, true, (19793/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [88, 89, 84, 27, 49, 5, 65], ⟨146, true, (189233/1000000)⟩⟩, ⟨.polynomial 19, [87, 90, 85, 19, 49, 6, 66], ⟨156, true, (146597/1000000)⟩⟩, ⟨.polynomial 20, [98, 5, 80, 31, 15, 87, 44], ⟨78, true, (17527/125000)⟩⟩, ⟨.polynomial 21, [54, 87, 102, 91, 104, 89, 78], ⟨456, true, (9797/50000)⟩⟩, ⟨.polynomial 22, [103, 4, 100, 90, 54, 88, 79], ⟨567, true, (65103/500000)⟩⟩, ⟨.polynomial 61, [99, 9, 94, 93, 32, 89, 71], ⟨469, true, (56239/250000)⟩⟩, ⟨.polynomial 62, [57, 43, 88, 37, 28, 91, 76], ⟨347, true, (97173/1000000)⟩⟩, ⟨.polynomial 24, [10, 43, 105, 91, 16, 5, 83], ⟨168, true, (51869/500000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (51869/500000)⟩, ⟨347, true, (97173/1000000)⟩, ⟨469, true, (56239/250000)⟩, ⟨567, true, (65103/500000)⟩, ⟨456, true, (9797/50000)⟩, ⟨78, true, (17527/125000)⟩, ⟨156, true, (146597/1000000)⟩, ⟨146, true, (189233/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [37, 86, 11, 104, 17, 3, 78], ⟨367, true, (49503/500000)⟩⟩, ⟨.polynomial 63, [35, 55, 32, 98, 112, 3, 73], ⟨69, true, (5003/50000)⟩⟩, ⟨.polynomial 29, [41, 110, 3], ⟨34, true, (191823/500000)⟩⟩, ⟨.polynomial 30, [112, 110, 7], ⟨45, true, (19097/50000)⟩⟩, ⟨.polynomial 32, [112, 9, 45], ⟨48, true, (354057/1000000)⟩⟩, ⟨.polynomial 33, [112, 109, 8], ⟨57, true, (158103/500000)⟩⟩, ⟨.polynomial 34, [110, 4, 57], ⟨79, true, (156911/500000)⟩⟩, ⟨.polynomial 35, [55, 25, 99], ⟨123, true, (165653/500000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (165653/500000)⟩, ⟨79, true, (156911/500000)⟩, ⟨57, true, (158103/500000)⟩, ⟨48, true, (354057/1000000)⟩, ⟨45, true, (19097/50000)⟩, ⟨34, true, (191823/500000)⟩, ⟨69, true, (5003/50000)⟩, ⟨367, true, (49503/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨123, true, (165653/500000)⟩, ⟨79, true, (156911/500000)⟩, ⟨57, true, (158103/500000)⟩, ⟨48, true, (354057/1000000)⟩, ⟨45, true, (19097/50000)⟩, ⟨34, true, (191823/500000)⟩, ⟨367, true, (49503/500000)⟩, ⟨168, true, (51869/500000)⟩, ⟨347, true, (97173/1000000)⟩, ⟨567, true, (65103/500000)⟩, ⟨456, true, (9797/50000)⟩, ⟨78, true, (17527/125000)⟩, ⟨146, true, (189233/1000000)⟩, ⟨267, true, (5817/62500)⟩, ⟨149, true, (101221/1000000)⟩, ⟨358, true, (12231/125000)⟩, ⟨139, true, (122099/1000000)⟩, ⟨129, true, (49473/500000)⟩, ⟨479, true, (83673/500000)⟩, ⟨147, true, (19793/125000)⟩, ⟨138, true, (118343/1000000)⟩, ⟨38, true, (98241/1000000)⟩, ⟨126, true, (4223/40000)⟩, ⟨29, true, (111003/1000000)⟩, ⟨36, true, (29299/200000)⟩, ⟨28, true, (1634/15625)⟩, ⟨468, true, (306841/1000000)⟩, ⟨235, true, (4899/15625)⟩, ⟨17, true, (159511/500000)⟩, ⟨24, true, (311489/1000000)⟩, ⟨249, true, (180153/250000)⟩, ⟨124, true, (175853/250000)⟩, ⟨35, true, (697709/1000000)⟩, ⟨37, true, (193473/1000000)⟩, ⟨27, true, (125489/1000000)⟩, ⟨167, true, (51781/500000)⟩, ⟨16, true, (6123/50000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2578661448039/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 36, 37, 42, 43, 44, 45, 47, 48, 50, 52, 57, 58, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [73, 13, 62], ⟨246, true, (8721/31250)⟩⟩, ⟨.polynomial 37, [23, 14, 36], ⟨127, true, (302209/1000000)⟩⟩, ⟨.polynomial 38, [10, 8, 64], ⟨346, true, (289179/1000000)⟩⟩, ⟨.polynomial 39, [11, 68, 21], ⟨349, true, (357519/1000000)⟩⟩, ⟨.polynomial 40, [71, 10, 13], ⟨356, true, (80553/250000)⟩⟩, ⟨.polynomial 42, [31, 50], ⟨248, true, (75197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [65, 79, 85, 40, 29, 50], ⟨279, false, (122569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 2, 85, 31, 83, 23, 68], ⟨169, true, (96087/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (96087/1000000)⟩, ⟨279, false, (122569/200000)⟩, ⟨248, true, (75197/500000)⟩, ⟨356, true, (80553/250000)⟩, ⟨349, true, (357519/1000000)⟩, ⟨346, true, (289179/1000000)⟩, ⟨127, true, (302209/1000000)⟩, ⟨246, true, (8721/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 75, 10, 41, 85, 23], ⟨578, true, (13617/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 76, 11, 42, 85, 25, 70], ⟨179, true, (103497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 76, 46, 34, 11, 75, 0], ⟨679, true, (63223/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [67, 21, 89, 91, 16, 43], ⟨36, true, (73531/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 22, 90, 92, 15, 89], ⟨68, true, (71267/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 20, 0, 49, 97, 13, 87], ⟨236, true, (138109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 80, 36, 0, 44, 10, 28], ⟨469, true, (114749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 34, 13, 88, 89, 84, 35], ⟨378, true, (95689/1000000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (95689/1000000)⟩, ⟨469, true, (114749/500000)⟩, ⟨236, true, (138109/1000000)⟩, ⟨68, true, (71267/500000)⟩, ⟨36, true, (73531/500000)⟩, ⟨679, true, (63223/500000)⟩, ⟨179, true, (103497/1000000)⟩, ⟨578, true, (13617/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [61, 78, 29, 89, 46, 1], ⟨479, true, (33881/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 2, 88, 16, 48, 34], ⟨126, true, (106139/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [11, 7, 89, 31, 100, 46, 94], ⟨16, true, (127299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 2, 84, 27, 85, 31, 11], ⟨167, true, (3257/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [58, 29, 26, 87, 89, 84, 46], ⟨478, true, (125009/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [61, 81, 0, 83, 50, 102, 46], ⟨27, true, (64633/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [59, 82, 13, 31, 54, 10, 43], ⟨37, true, (97941/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [60, 83, 14, 32, 50, 9, 97], ⟨237, true, (133649/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (133649/1000000)⟩, ⟨37, true, (97941/500000)⟩, ⟨27, true, (64633/500000)⟩, ⟨478, true, (125009/1000000)⟩, ⟨167, true, (3257/31250)⟩, ⟨16, true, (127299/1000000)⟩, ⟨126, true, (106139/1000000)⟩, ⟨479, true, (33881/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨237, true, (133649/1000000)⟩, ⟨37, true, (97941/500000)⟩, ⟨27, true, (64633/500000)⟩, ⟨478, true, (125009/1000000)⟩, ⟨167, true, (3257/31250)⟩, ⟨16, true, (127299/1000000)⟩, ⟨126, true, (106139/1000000)⟩, ⟨378, true, (95689/1000000)⟩, ⟨469, true, (114749/500000)⟩, ⟨236, true, (138109/1000000)⟩, ⟨36, true, (73531/500000)⟩, ⟨679, true, (63223/500000)⟩, ⟨179, true, (103497/1000000)⟩, ⟨169, true, (96087/1000000)⟩, ⟨248, true, (75197/500000)⟩, ⟨346, true, (289179/1000000)⟩, ⟨246, true, (8721/31250)⟩, ⟨57, true, (158103/500000)⟩, ⟨45, true, (19097/50000)⟩, ⟨367, true, (49503/500000)⟩, ⟨347, true, (97173/1000000)⟩, ⟨78, true, (17527/125000)⟩, ⟨146, true, (189233/1000000)⟩, ⟨267, true, (5817/62500)⟩, ⟨149, true, (101221/1000000)⟩, ⟨358, true, (12231/125000)⟩, ⟨129, true, (49473/500000)⟩, ⟨38, true, (98241/1000000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 18, 21, 23, 26, 28, 30, 32, 35, 36, 37, 38, 39, 41, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [64, 19], ⟨35, true, (87357/125000)⟩⟩, ⟨.polynomial 44, [52, 5], ⟨124, true, (352037/500000)⟩⟩, ⟨.polynomial 45, [53, 13], ⟨249, true, (90787/125000)⟩⟩, ⟨.polynomial 46, [5, 71, 65], ⟨24, true, (157633/500000)⟩⟩, ⟨.polynomial 47, [5, 72, 24], ⟨34, true, (77211/200000)⟩⟩, ⟨.polynomial 48, [15, 10, 60], ⟨13, true, (367361/1000000)⟩⟩, ⟨.polynomial 49, [75, 11, 28], ⟨14, true, (102383/250000)⟩⟩, ⟨.polynomial 50, [75, 28, 10], ⟨48, true, (14329/40000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (14329/40000)⟩, ⟨14, true, (102383/250000)⟩, ⟨13, true, (367361/1000000)⟩, ⟨34, true, (77211/200000)⟩, ⟨24, true, (157633/500000)⟩, ⟨249, true, (90787/125000)⟩, ⟨124, true, (352037/500000)⟩, ⟨35, true, (87357/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [13, 72, 12], ⟨17, true, (324523/1000000)⟩⟩, ⟨.polynomial 52, [9, 70, 65], ⟨235, true, (319649/1000000)⟩⟩, ⟨.polynomial 53, [19, 16, 65], ⟨123, true, (10539/31250)⟩⟩, ⟨.polynomial 55, [17, 34, 15], ⟨127, true, (60687/200000)⟩⟩, ⟨.polynomial 56, [63, 15, 61], ⟨468, true, (311009/1000000)⟩⟩, ⟨.polynomial 3, [86, 79, 85, 40, 61], ⟨28, true, (26227/250000)⟩⟩, ⟨.polynomial 4, [9, 81, 13, 83, 60], ⟨36, true, (73773/500000)⟩⟩, ⟨.polynomial 5, [84, 81, 7, 82, 61], ⟨68, true, (143101/1000000)⟩⟩]
def state18 : List Endpoint := [⟨68, true, (143101/1000000)⟩, ⟨36, true, (73773/500000)⟩, ⟨28, true, (26227/250000)⟩, ⟨468, true, (311009/1000000)⟩, ⟨127, true, (60687/200000)⟩, ⟨123, true, (10539/31250)⟩, ⟨235, true, (319649/1000000)⟩, ⟨17, true, (324523/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [5, 30, 79, 14, 49], ⟨234, true, (70221/500000)⟩⟩, ⟨.polynomial 6, [15, 77, 33, 43, 52], ⟨126, true, (106209/1000000)⟩⟩, ⟨.polynomial 7, [91, 43, 17, 81, 58], ⟨38, true, (98399/1000000)⟩⟩, ⟨.polynomial 8, [8, 77, 82, 78, 60], ⟨138, true, (119321/1000000)⟩⟩, ⟨.polynomial 59, [18, 71, 82, 42, 56], ⟨147, true, (159277/1000000)⟩⟩, ⟨.polynomial 9, [83, 29, 18, 72, 57], ⟨479, true, (170419/1000000)⟩⟩, ⟨.polynomial 10, [93, 46, 87, 20, 67], ⟨129, true, (4973/50000)⟩⟩, ⟨.polynomial 11, [17, 73, 88, 80, 66], ⟨139, true, (61839/500000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (61839/500000)⟩, ⟨129, true, (4973/50000)⟩, ⟨479, true, (170419/1000000)⟩, ⟨147, true, (159277/1000000)⟩, ⟨138, true, (119321/1000000)⟩, ⟨38, true, (98399/1000000)⟩, ⟨126, true, (106209/1000000)⟩, ⟨234, true, (70221/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [5, 77, 90, 82, 68], ⟨358, true, (97867/1000000)⟩⟩, ⟨.polynomial 15, [22, 75, 2, 77, 59], ⟨149, true, (101987/1000000)⟩⟩, ⟨.polynomial 60, [8, 94, 30, 22, 14, 95, 71], ⟨267, true, (94231/1000000)⟩⟩, ⟨.polynomial 17, [39, 10, 81, 25, 3, 89, 62], ⟨137, true, (104411/1000000)⟩⟩, ⟨.polynomial 18, [87, 88, 83, 25, 43, 5, 66], ⟨146, true, (190831/1000000)⟩⟩, ⟨.polynomial 20, [93, 4, 78, 28, 13, 85, 58], ⟨78, true, (140679/1000000)⟩⟩, ⟨.polynomial 21, [48, 85, 97, 89, 99, 87, 77], ⟨456, true, (197531/1000000)⟩⟩, ⟨.polynomial 22, [98, 3, 95, 88, 48, 86, 78], ⟨567, true, (65591/500000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (65591/500000)⟩, ⟨456, true, (197531/1000000)⟩, ⟨78, true, (140679/1000000)⟩, ⟨146, true, (190831/1000000)⟩, ⟨137, true, (104411/1000000)⟩, ⟨267, true, (94231/1000000)⟩, ⟨149, true, (101987/1000000)⟩, ⟨358, true, (97867/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [50, 39, 85, 33, 24, 88, 74], ⟨347, true, (10049/100000)⟩⟩, ⟨.polynomial 25, [32, 82, 8, 97, 14, 1, 75], ⟨367, true, (49631/500000)⟩⟩, ⟨.polynomial 63, [30, 47, 27, 94, 105, 42, 71], ⟨69, true, (20473/200000)⟩⟩, ⟨.polynomial 29, [36, 103, 2], ⟨34, true, (97343/250000)⟩⟩, ⟨.polynomial 30, [105, 103, 5], ⟨45, true, (383531/1000000)⟩⟩, ⟨.polynomial 33, [104, 101, 5], ⟨57, true, (158591/500000)⟩⟩, ⟨.polynomial 34, [102, 3, 49], ⟨79, true, (321811/1000000)⟩⟩, ⟨.polynomial 35, [48, 21, 94], ⟨123, true, (168659/500000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (168659/500000)⟩, ⟨79, true, (321811/1000000)⟩, ⟨57, true, (158591/500000)⟩, ⟨45, true, (383531/1000000)⟩, ⟨34, true, (97343/250000)⟩, ⟨69, true, (20473/200000)⟩, ⟨367, true, (49631/500000)⟩, ⟨347, true, (10049/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨123, true, (168659/500000)⟩, ⟨79, true, (321811/1000000)⟩, ⟨57, true, (158591/500000)⟩, ⟨45, true, (383531/1000000)⟩, ⟨34, true, (97343/250000)⟩, ⟨367, true, (49631/500000)⟩, ⟨347, true, (10049/100000)⟩, ⟨567, true, (65591/500000)⟩, ⟨456, true, (197531/1000000)⟩, ⟨78, true, (140679/1000000)⟩, ⟨146, true, (190831/1000000)⟩, ⟨267, true, (94231/1000000)⟩, ⟨149, true, (101987/1000000)⟩, ⟨358, true, (97867/1000000)⟩, ⟨139, true, (61839/500000)⟩, ⟨129, true, (4973/50000)⟩, ⟨479, true, (170419/1000000)⟩, ⟨147, true, (159277/1000000)⟩, ⟨138, true, (119321/1000000)⟩, ⟨38, true, (98399/1000000)⟩, ⟨126, true, (106209/1000000)⟩, ⟨36, true, (73773/500000)⟩, ⟨28, true, (26227/250000)⟩, ⟨468, true, (311009/1000000)⟩, ⟨235, true, (319649/1000000)⟩, ⟨17, true, (324523/1000000)⟩, ⟨24, true, (157633/500000)⟩, ⟨249, true, (90787/125000)⟩, ⟨124, true, (352037/500000)⟩, ⟨35, true, (87357/125000)⟩, ⟨237, true, (133649/1000000)⟩, ⟨37, true, (97941/500000)⟩, ⟨167, true, (3257/31250)⟩, ⟨16, true, (127299/1000000)⟩, ⟨679, true, (63223/500000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 30, 31, 36, 37, 38, 39, 40, 41, 44, 45, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [68, 11, 57], ⟨246, true, (280231/1000000)⟩⟩, ⟨.polynomial 37, [21, 12, 33], ⟨127, true, (38083/125000)⟩⟩, ⟨.polynomial 65, [13, 68, 36], ⟨279, true, (313677/1000000)⟩⟩, ⟨.polynomial 38, [9, 8, 60], ⟨346, true, (18297/62500)⟩⟩, ⟨.polynomial 39, [10, 64, 20], ⟨349, true, (363909/1000000)⟩⟩, ⟨.polynomial 40, [67, 10, 12], ⟨356, true, (80861/250000)⟩⟩, ⟨.polynomial 42, [29, 49], ⟨248, true, (152437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 1, 80, 28, 78, 21, 63], ⟨169, true, (19251/200000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (19251/200000)⟩, ⟨248, true, (152437/1000000)⟩, ⟨356, true, (80861/250000)⟩, ⟨349, true, (363909/1000000)⟩, ⟨346, true, (18297/62500)⟩, ⟨279, true, (313677/1000000)⟩, ⟨127, true, (38083/125000)⟩, ⟨246, true, (280231/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [62, 70, 10, 39, 80, 21], ⟨578, true, (27263/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 71, 11, 40, 80, 23, 65], ⟨179, true, (104101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 71, 43, 31, 11, 70, 0], ⟨679, true, (127723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 19, 84, 86, 15, 40], ⟨36, true, (147997/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [49, 44, 82, 45, 91, 12, 42], ⟨236, true, (35071/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 74, 33, 0, 40, 8, 25], ⟨469, true, (232109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 31, 12, 82, 83, 78, 32], ⟨378, true, (5987/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [58, 72, 26, 83, 42, 1], ⟨479, true, (42721/250000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (42721/250000)⟩, ⟨378, true, (5987/62500)⟩, ⟨469, true, (232109/1000000)⟩, ⟨236, true, (35071/250000)⟩, ⟨36, true, (147997/1000000)⟩, ⟨679, true, (127723/1000000)⟩, ⟨179, true, (104101/1000000)⟩, ⟨578, true, (27263/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [58, 2, 82, 15, 44, 31], ⟨126, true, (13313/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 3, 83, 16, 61, 29], ⟨146, false, (7354/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [60, 2, 15, 86, 60], ⟨279, false, (612611/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 85, 30, 96, 44, 90], ⟨16, true, (128147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 4, 80, 26, 81, 30, 12], ⟨167, true, (104437/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [57, 28, 26, 83, 85, 80, 44], ⟨478, true, (125633/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [60, 77, 0, 79, 48, 98, 44], ⟨27, true, (64957/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [58, 78, 14, 30, 52, 11, 42], ⟨37, true, (196331/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (196331/1000000)⟩, ⟨27, true, (64957/500000)⟩, ⟨478, true, (125633/1000000)⟩, ⟨167, true, (104437/1000000)⟩, ⟨16, true, (128147/1000000)⟩, ⟨279, false, (612611/1000000)⟩, ⟨146, false, (7354/15625)⟩, ⟨126, true, (13313/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [59, 79, 15, 31, 48, 11, 93], ⟨237, true, (26989/200000)⟩⟩, ⟨.polynomial 43, [95, 30], ⟨35, true, (87389/125000)⟩⟩, ⟨.polynomial 44, [83, 5], ⟨124, true, (704287/1000000)⟩⟩, ⟨.polynomial 45, [84, 16], ⟨249, true, (727573/1000000)⟩⟩, ⟨.polynomial 46, [5, 102, 96], ⟨24, true, (157957/500000)⟩⟩, ⟨.polynomial 47, [5, 103, 35], ⟨34, true, (389821/1000000)⟩⟩, ⟨.polynomial 49, [105, 10, 40], ⟨14, true, (205989/500000)⟩⟩, ⟨.polynomial 50, [105, 40, 9], ⟨48, true, (22457/62500)⟩⟩]
def state25 : List Endpoint := [⟨48, true, (22457/62500)⟩, ⟨14, true, (205989/500000)⟩, ⟨34, true, (389821/1000000)⟩, ⟨24, true, (157957/500000)⟩, ⟨249, true, (727573/1000000)⟩, ⟨124, true, (704287/1000000)⟩, ⟨35, true, (87389/125000)⟩, ⟨237, true, (26989/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨48, true, (22457/62500)⟩, ⟨14, true, (205989/500000)⟩, ⟨34, true, (389821/1000000)⟩, ⟨24, true, (157957/500000)⟩, ⟨249, true, (727573/1000000)⟩, ⟨124, true, (704287/1000000)⟩, ⟨35, true, (87389/125000)⟩, ⟨237, true, (26989/200000)⟩, ⟨37, true, (196331/1000000)⟩, ⟨478, true, (125633/1000000)⟩, ⟨167, true, (104437/1000000)⟩, ⟨16, true, (128147/1000000)⟩, ⟨146, false, (7354/15625)⟩, ⟨126, true, (13313/125000)⟩, ⟨378, true, (5987/62500)⟩, ⟨469, true, (232109/1000000)⟩, ⟨236, true, (35071/250000)⟩, ⟨679, true, (127723/1000000)⟩, ⟨179, true, (104101/1000000)⟩, ⟨169, true, (19251/200000)⟩, ⟨248, true, (152437/1000000)⟩, ⟨346, true, (18297/62500)⟩, ⟨246, true, (280231/1000000)⟩, ⟨57, true, (158591/500000)⟩, ⟨45, true, (383531/1000000)⟩, ⟨146, true, (190831/1000000)⟩, ⟨267, true, (94231/1000000)⟩, ⟨149, true, (101987/1000000)⟩, ⟨358, true, (97867/1000000)⟩, ⟨129, true, (4973/50000)⟩, ⟨38, true, (98399/1000000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22, 24, 25, 28, 31, 34, 35, 42, 43, 44, 45, 47, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [11, 66, 10], ⟨17, true, (20349/62500)⟩⟩, ⟨.polynomial 52, [8, 64, 59], ⟨235, true, (64189/200000)⟩⟩, ⟨.polynomial 53, [18, 15, 59], ⟨123, true, (84947/250000)⟩⟩, ⟨.polynomial 55, [16, 29, 13], ⟨127, true, (76293/250000)⟩⟩, ⟨.polynomial 56, [57, 13, 55], ⟨468, true, (311633/1000000)⟩⟩, ⟨.polynomial 3, [80, 73, 79, 35, 55], ⟨28, true, (52479/500000)⟩⟩, ⟨.polynomial 4, [8, 75, 12, 77, 54], ⟨36, true, (148093/1000000)⟩⟩, ⟨.polynomial 5, [78, 75, 7, 76, 55], ⟨68, true, (8953/62500)⟩⟩]
def state26 : List Endpoint := [⟨68, true, (8953/62500)⟩, ⟨36, true, (148093/1000000)⟩, ⟨28, true, (52479/500000)⟩, ⟨468, true, (311633/1000000)⟩, ⟨127, true, (76293/250000)⟩, ⟨123, true, (84947/250000)⟩, ⟨235, true, (64189/200000)⟩, ⟨17, true, (20349/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [5, 28, 73, 13, 44], ⟨234, true, (141767/1000000)⟩⟩, ⟨.polynomial 6, [14, 71, 31, 38, 47], ⟨126, true, (106527/1000000)⟩⟩, ⟨.polynomial 7, [85, 38, 16, 75, 53], ⟨38, true, (98433/1000000)⟩⟩, ⟨.polynomial 8, [8, 71, 76, 72, 55], ⟨138, true, (119679/1000000)⟩⟩, ⟨.polynomial 59, [17, 65, 76, 37, 51], ⟨147, true, (399/2500)⟩⟩, ⟨.polynomial 9, [77, 28, 17, 66, 52], ⟨479, true, (21389/125000)⟩⟩, ⟨.polynomial 10, [87, 41, 81, 19, 61], ⟨129, true, (99581/1000000)⟩⟩, ⟨.polynomial 66, [76, 34, 72, 42, 27], ⟨139, true, (62179/500000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (62179/500000)⟩, ⟨129, true, (99581/1000000)⟩, ⟨479, true, (21389/125000)⟩, ⟨147, true, (399/2500)⟩, ⟨138, true, (119679/1000000)⟩, ⟨38, true, (98433/1000000)⟩, ⟨126, true, (106527/1000000)⟩, ⟨234, true, (141767/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [5, 71, 84, 76, 62], ⟨358, true, (97871/1000000)⟩⟩, ⟨.polynomial 15, [21, 69, 2, 71, 54], ⟨149, true, (1277/12500)⟩⟩, ⟨.polynomial 60, [8, 88, 28, 21, 14, 89, 65], ⟨267, true, (11833/125000)⟩⟩, ⟨.polynomial 17, [37, 10, 75, 24, 3, 83, 57], ⟨137, true, (2619/25000)⟩⟩, ⟨.polynomial 18, [81, 82, 77, 24, 41, 5, 61], ⟨146, true, (47877/250000)⟩⟩, ⟨.polynomial 20, [87, 4, 72, 27, 13, 79, 53], ⟨78, true, (7037/50000)⟩⟩, ⟨.polynomial 21, [46, 79, 91, 83, 93, 81, 71], ⟨456, true, (39551/200000)⟩⟩, ⟨.polynomial 22, [92, 3, 89, 82, 46, 80, 72], ⟨567, true, (131369/1000000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (131369/1000000)⟩, ⟨456, true, (39551/200000)⟩, ⟨78, true, (7037/50000)⟩, ⟨146, true, (47877/250000)⟩, ⟨137, true, (2619/25000)⟩, ⟨267, true, (11833/125000)⟩, ⟨149, true, (1277/12500)⟩, ⟨358, true, (97871/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [48, 38, 79, 32, 24, 82, 69], ⟨347, true, (12609/125000)⟩⟩, ⟨.polynomial 25, [31, 76, 8, 91, 14, 1, 70], ⟨367, true, (24829/250000)⟩⟩, ⟨.polynomial 63, [29, 45, 27, 88, 99, 41, 66], ⟨69, true, (103033/1000000)⟩⟩, ⟨.polynomial 29, [35, 97, 2], ⟨34, true, (390203/1000000)⟩⟩, ⟨.polynomial 30, [99, 97, 5], ⟨45, true, (76751/200000)⟩⟩, ⟨.polynomial 33, [98, 95, 5], ⟨57, true, (317369/1000000)⟩⟩, ⟨.polynomial 34, [96, 3, 47], ⟨79, true, (80939/250000)⟩⟩, ⟨.polynomial 35, [47, 21, 88], ⟨123, true, (339811/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (339811/1000000)⟩, ⟨79, true, (80939/250000)⟩, ⟨57, true, (317369/1000000)⟩, ⟨45, true, (76751/200000)⟩, ⟨34, true, (390203/1000000)⟩, ⟨69, true, (103033/1000000)⟩, ⟨367, true, (24829/250000)⟩, ⟨347, true, (12609/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 64, [96, 13, 85], ⟨246, true, (35083/125000)⟩⟩, ⟨.polynomial 37, [23, 14, 43], ⟨127, true, (76407/250000)⟩⟩, ⟨.polynomial 65, [15, 96, 51], ⟨279, true, (315387/1000000)⟩⟩, ⟨.polynomial 38, [10, 9, 88], ⟨346, true, (73297/250000)⟩⟩, ⟨.polynomial 39, [11, 92, 22], ⟨349, true, (45623/125000)⟩⟩, ⟨.polynomial 40, [95, 11, 13], ⟨356, true, (64737/200000)⟩⟩, ⟨.polynomial 42, [33, 77], ⟨248, true, (152743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 1, 108, 32, 106, 23, 91], ⟨169, true, (96327/1000000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (96327/1000000)⟩, ⟨248, true, (152743/1000000)⟩, ⟨356, true, (64737/200000)⟩, ⟨349, true, (45623/125000)⟩, ⟨346, true, (73297/250000)⟩, ⟨279, true, (315387/1000000)⟩, ⟨127, true, (76407/250000)⟩, ⟨246, true, (35083/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [90, 98, 10, 48, 108, 23], ⟨578, true, (54537/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 99, 11, 49, 108, 25, 93], ⟨179, true, (52177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 99, 53, 35, 11, 98, 0], ⟨679, true, (128063/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [91, 20, 112, 114, 15, 49], ⟨36, true, (29629/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [77, 54, 110, 55, 119, 12, 51], ⟨236, true, (141017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 102, 35, 0, 49, 8, 27], ⟨469, true, (232709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [86, 33, 12, 110, 111, 106, 34], ⟨378, true, (9583/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [86, 100, 28, 111, 51, 1], ⟨479, true, (171219/1000000)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (171219/1000000)⟩, ⟨378, true, (9583/100000)⟩, ⟨469, true, (232709/1000000)⟩, ⟨236, true, (141017/1000000)⟩, ⟨36, true, (29629/200000)⟩, ⟨679, true, (128063/1000000)⟩, ⟨179, true, (52177/500000)⟩, ⟨578, true, (54537/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨479, true, (171219/1000000)⟩, ⟨378, true, (9583/100000)⟩, ⟨469, true, (232709/1000000)⟩, ⟨236, true, (141017/1000000)⟩, ⟨36, true, (29629/200000)⟩, ⟨679, true, (128063/1000000)⟩, ⟨179, true, (52177/500000)⟩, ⟨578, true, (54537/500000)⟩, ⟨169, true, (96327/1000000)⟩, ⟨248, true, (152743/1000000)⟩, ⟨346, true, (73297/250000)⟩, ⟨279, true, (315387/1000000)⟩, ⟨246, true, (35083/125000)⟩, ⟨57, true, (317369/1000000)⟩, ⟨45, true, (76751/200000)⟩, ⟨367, true, (24829/250000)⟩, ⟨347, true, (12609/125000)⟩, ⟨567, true, (131369/1000000)⟩, ⟨78, true, (7037/50000)⟩, ⟨146, true, (47877/250000)⟩, ⟨267, true, (11833/125000)⟩, ⟨149, true, (1277/12500)⟩, ⟨358, true, (97871/1000000)⟩, ⟨129, true, (99581/1000000)⟩, ⟨38, true, (98433/1000000)⟩, ⟨28, true, (52479/500000)⟩, ⟨468, true, (311633/1000000)⟩, ⟨235, true, (64189/200000)⟩, ⟨17, true, (20349/62500)⟩, ⟨24, true, (157957/500000)⟩, ⟨124, true, (704287/1000000)⟩, ⟨35, true, (87389/125000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 18, 19, 22, 23, 24, 26, 27, 29, 30, 31, 33, 37, 42, 43, 46, 47, 51, 53, 54, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [39, 2, 63, 12, 30, 23], ⟨126, true, (21323/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [40, 3, 64, 13, 42, 22], ⟨146, false, (235059/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [41, 2, 13, 67, 41], ⟨279, false, (153069/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 66, 23, 77, 31, 71], ⟨16, true, (128327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 4, 61, 20, 62, 23, 12], ⟨167, true, (26131/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [38, 22, 20, 64, 66, 61, 31], ⟨478, true, (62863/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [41, 58, 0, 60, 35, 79, 31], ⟨27, true, (16253/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [39, 59, 14, 24, 38, 11, 31], ⟨37, true, (9821/50000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (9821/50000)⟩, ⟨27, true, (16253/125000)⟩, ⟨478, true, (62863/500000)⟩, ⟨167, true, (26131/250000)⟩, ⟨16, true, (128327/1000000)⟩, ⟨279, false, (153069/250000)⟩, ⟨146, false, (235059/500000)⟩, ⟨126, true, (21323/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [40, 60, 15, 25, 35, 11, 74], ⟨237, true, (33817/250000)⟩⟩, ⟨.polynomial 43, [76, 24], ⟨35, true, (349583/500000)⟩⟩, ⟨.polynomial 44, [64, 5], ⟨124, true, (352187/500000)⟩⟩, ⟨.polynomial 45, [65, 16], ⟨249, true, (727913/1000000)⟩⟩, ⟨.polynomial 46, [5, 83, 77], ⟨24, true, (39503/125000)⟩⟩, ⟨.polynomial 47, [5, 84, 29], ⟨34, true, (97573/250000)⟩⟩, ⟨.polynomial 49, [86, 10, 33], ⟨14, true, (82567/200000)⟩⟩, ⟨.polynomial 50, [86, 33, 9], ⟨48, true, (179733/500000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (179733/500000)⟩, ⟨14, true, (82567/200000)⟩, ⟨34, true, (97573/250000)⟩, ⟨24, true, (39503/125000)⟩, ⟨249, true, (727913/1000000)⟩, ⟨124, true, (352187/500000)⟩, ⟨35, true, (349583/500000)⟩, ⟨237, true, (33817/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 51, [12, 83, 11], ⟨17, true, (325851/1000000)⟩⟩, ⟨.polynomial 52, [8, 81, 76], ⟨235, true, (80317/250000)⟩⟩, ⟨.polynomial 53, [21, 17, 76], ⟨123, true, (42579/125000)⟩⟩, ⟨.polynomial 55, [18, 39, 14], ⟨127, true, (305803/1000000)⟩⟩, ⟨.polynomial 56, [74, 14, 72], ⟨468, true, (155863/500000)⟩⟩, ⟨.polynomial 3, [97, 90, 96, 45, 72], ⟨28, true, (104969/1000000)⟩⟩, ⟨.polynomial 4, [8, 92, 12, 94, 71], ⟨36, true, (37041/250000)⟩⟩, ⟨.polynomial 5, [95, 92, 7, 93, 72], ⟨68, true, (143269/1000000)⟩⟩]
def state34 : List Endpoint := [⟨68, true, (143269/1000000)⟩, ⟨36, true, (37041/250000)⟩, ⟨28, true, (104969/1000000)⟩, ⟨468, true, (155863/500000)⟩, ⟨127, true, (305803/1000000)⟩, ⟨123, true, (42579/125000)⟩, ⟨235, true, (80317/250000)⟩, ⟨17, true, (325851/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [5, 33, 90, 13, 61], ⟨234, true, (71029/500000)⟩⟩, ⟨.polynomial 6, [14, 88, 37, 48, 64], ⟨126, true, (1666/15625)⟩⟩, ⟨.polynomial 7, [102, 48, 16, 92, 70], ⟨38, true, (2461/25000)⟩⟩, ⟨.polynomial 8, [8, 88, 93, 89, 72], ⟨138, true, (59899/500000)⟩⟩, ⟨.polynomial 59, [17, 82, 93, 47, 68], ⟨147, true, (19967/125000)⟩⟩, ⟨.polynomial 9, [94, 31, 17, 83, 69], ⟨479, true, (2141/12500)⟩⟩, ⟨.polynomial 10, [104, 51, 98, 19, 78], ⟨129, true, (99613/1000000)⟩⟩, ⟨.polynomial 66, [93, 39, 89, 52, 29], ⟨139, true, (31153/250000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (31153/250000)⟩, ⟨129, true, (99613/1000000)⟩, ⟨479, true, (2141/12500)⟩, ⟨147, true, (19967/125000)⟩, ⟨138, true, (59899/500000)⟩, ⟨38, true, (2461/25000)⟩, ⟨126, true, (1666/15625)⟩, ⟨234, true, (71029/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [5, 88, 101, 93, 79], ⟨358, true, (6117/62500)⟩⟩, ⟨.polynomial 15, [21, 86, 2, 88, 71], ⟨149, true, (51103/500000)⟩⟩, ⟨.polynomial 60, [8, 105, 29, 21, 14, 106, 82], ⟨267, true, (47403/500000)⟩⟩, ⟨.polynomial 17, [41, 10, 92, 24, 3, 100, 74], ⟨137, true, (13109/125000)⟩⟩, ⟨.polynomial 18, [98, 99, 94, 24, 46, 5, 78], ⟨146, true, (9581/50000)⟩⟩, ⟨.polynomial 20, [104, 4, 89, 27, 13, 96, 70], ⟨78, true, (8797/62500)⟩⟩, ⟨.polynomial 21, [52, 96, 108, 100, 110, 98, 88], ⟨456, true, (197787/1000000)⟩⟩, ⟨.polynomial 22, [109, 3, 106, 99, 52, 97, 89], ⟨567, true, (131411/1000000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (131411/1000000)⟩, ⟨456, true, (197787/1000000)⟩, ⟨78, true, (8797/62500)⟩, ⟨146, true, (9581/50000)⟩, ⟨137, true, (13109/125000)⟩, ⟨267, true, (47403/500000)⟩, ⟨149, true, (51103/500000)⟩, ⟨358, true, (6117/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨567, true, (131411/1000000)⟩, ⟨456, true, (197787/1000000)⟩, ⟨78, true, (8797/62500)⟩, ⟨146, true, (9581/50000)⟩, ⟨267, true, (47403/500000)⟩, ⟨149, true, (51103/500000)⟩, ⟨358, true, (6117/62500)⟩, ⟨139, true, (31153/250000)⟩, ⟨129, true, (99613/1000000)⟩, ⟨479, true, (2141/12500)⟩, ⟨147, true, (19967/125000)⟩, ⟨138, true, (59899/500000)⟩, ⟨38, true, (2461/25000)⟩, ⟨126, true, (1666/15625)⟩, ⟨36, true, (37041/250000)⟩, ⟨28, true, (104969/1000000)⟩, ⟨468, true, (155863/500000)⟩, ⟨235, true, (80317/250000)⟩, ⟨17, true, (325851/1000000)⟩, ⟨48, true, (179733/500000)⟩, ⟨14, true, (82567/200000)⟩, ⟨24, true, (39503/125000)⟩, ⟨249, true, (727913/1000000)⟩, ⟨124, true, (352187/500000)⟩, ⟨35, true, (349583/500000)⟩, ⟨237, true, (33817/250000)⟩, ⟨37, true, (9821/50000)⟩, ⟨167, true, (26131/250000)⟩, ⟨16, true, (128327/1000000)⟩, ⟨378, true, (9583/100000)⟩, ⟨469, true, (232709/1000000)⟩, ⟨236, true, (141017/1000000)⟩, ⟨679, true, (128063/1000000)⟩, ⟨169, true, (96327/1000000)⟩, ⟨45, true, (76751/200000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 41, 42, 43, 45, 48, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 62, [34, 29, 58, 26, 19, 61, 49], ⟨347, true, (100939/1000000)⟩⟩, ⟨.polynomial 25, [25, 55, 7, 70, 13, 1, 50], ⟨367, true, (1552/15625)⟩⟩, ⟨.polynomial 63, [23, 35, 22, 67, 78, 32, 46], ⟨69, true, (51613/500000)⟩⟩, ⟨.polynomial 29, [29, 76, 2], ⟨34, true, (390359/1000000)⟩⟩, ⟨.polynomial 30, [78, 76, 5], ⟨45, true, (383787/1000000)⟩⟩, ⟨.polynomial 33, [77, 74, 5], ⟨57, true, (317411/1000000)⟩⟩, ⟨.polynomial 34, [75, 3, 38], ⟨79, true, (324289/1000000)⟩⟩, ⟨.polynomial 35, [38, 20, 67], ⟨123, true, (340641/1000000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (340641/1000000)⟩, ⟨79, true, (324289/1000000)⟩, ⟨57, true, (317411/1000000)⟩, ⟨45, true, (383787/1000000)⟩, ⟨34, true, (390359/1000000)⟩, ⟨69, true, (51613/500000)⟩, ⟨367, true, (1552/15625)⟩, ⟨347, true, (100939/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [75, 12, 64], ⟨246, true, (140403/500000)⟩⟩, ⟨.polynomial 37, [22, 13, 36], ⟨127, true, (152977/500000)⟩⟩, ⟨.polynomial 65, [14, 75, 42], ⟨279, true, (315869/1000000)⟩⟩, ⟨.polynomial 38, [10, 9, 67], ⟨346, true, (293267/1000000)⟩⟩, ⟨.polynomial 39, [11, 71, 21], ⟨349, true, (365219/1000000)⟩⟩, ⟨.polynomial 40, [74, 11, 13], ⟨356, true, (323739/1000000)⟩⟩, ⟨.polynomial 42, [30, 57], ⟨248, true, (38197/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 1, 87, 29, 85, 22, 70], ⟨169, true, (48177/500000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (48177/500000)⟩, ⟨248, true, (38197/250000)⟩, ⟨356, true, (323739/1000000)⟩, ⟨349, true, (365219/1000000)⟩, ⟨346, true, (293267/1000000)⟩, ⟨279, true, (315869/1000000)⟩, ⟨127, true, (152977/500000)⟩, ⟨246, true, (140403/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [69, 77, 10, 42, 87, 22], ⟨578, true, (109079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 78, 11, 43, 87, 24, 72], ⟨179, true, (104447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 78, 46, 32, 11, 77, 0], ⟨679, true, (128161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 20, 91, 93, 15, 43], ⟨36, true, (148173/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [57, 47, 89, 48, 98, 12, 45], ⟨236, true, (141231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 81, 34, 0, 43, 8, 26], ⟨469, true, (116433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 32, 12, 89, 90, 85, 33], ⟨378, true, (95843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [66, 79, 27, 90, 45, 1], ⟨479, true, (42827/250000)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (42827/250000)⟩, ⟨378, true, (95843/1000000)⟩, ⟨469, true, (116433/500000)⟩, ⟨236, true, (141231/1000000)⟩, ⟨36, true, (148173/1000000)⟩, ⟨679, true, (128161/1000000)⟩, ⟨179, true, (104447/1000000)⟩, ⟨578, true, (109079/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 2, 89, 15, 47, 32], ⟨126, true, (2133/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 3, 90, 16, 69, 30], ⟨146, false, (58743/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [68, 2, 15, 93, 68], ⟨279, false, (612187/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 92, 31, 103, 45, 97], ⟨16, true, (128373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 4, 87, 27, 88, 31, 12], ⟨167, true, (5227/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [65, 29, 27, 90, 92, 87, 45], ⟨478, true, (6287/50000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [68, 84, 0, 86, 51, 105, 45], ⟨27, true, (130043/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [66, 85, 14, 31, 55, 11, 43], ⟨37, true, (98219/500000)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (98219/500000)⟩, ⟨27, true, (130043/1000000)⟩, ⟨478, true, (6287/50000)⟩, ⟨167, true, (5227/50000)⟩, ⟨16, true, (128373/1000000)⟩, ⟨279, false, (612187/1000000)⟩, ⟨146, false, (58743/125000)⟩, ⟨126, true, (2133/20000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨37, true, (98219/500000)⟩, ⟨27, true, (130043/1000000)⟩, ⟨478, true, (6287/50000)⟩, ⟨167, true, (5227/50000)⟩, ⟨16, true, (128373/1000000)⟩, ⟨146, false, (58743/125000)⟩, ⟨126, true, (2133/20000)⟩, ⟨378, true, (95843/1000000)⟩, ⟨469, true, (116433/500000)⟩, ⟨236, true, (141231/1000000)⟩, ⟨679, true, (128161/1000000)⟩, ⟨179, true, (104447/1000000)⟩, ⟨578, true, (109079/1000000)⟩, ⟨169, true, (48177/500000)⟩, ⟨248, true, (38197/250000)⟩, ⟨346, true, (293267/1000000)⟩, ⟨246, true, (140403/500000)⟩, ⟨57, true, (317411/1000000)⟩, ⟨45, true, (383787/1000000)⟩, ⟨367, true, (1552/15625)⟩, ⟨347, true, (100939/1000000)⟩, ⟨567, true, (131411/1000000)⟩, ⟨78, true, (8797/62500)⟩, ⟨146, true, (9581/50000)⟩, ⟨267, true, (47403/500000)⟩, ⟨149, true, (51103/500000)⟩, ⟨358, true, (6117/62500)⟩, ⟨129, true, (99613/1000000)⟩, ⟨38, true, (2461/25000)⟩, ⟨235, true, (80317/250000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 26, 27, 30, 31, 32, 34, 35, 36, 37, 38, 40, 44, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [30, 49, 12, 21, 29, 9, 63], ⟨237, true, (135353/1000000)⟩⟩, ⟨.polynomial 43, [65, 20], ⟨35, true, (349589/500000)⟩⟩, ⟨.polynomial 44, [53, 5], ⟨124, true, (70439/100000)⟩⟩, ⟨.polynomial 45, [54, 13], ⟨249, true, (728011/1000000)⟩⟩, ⟨.polynomial 46, [5, 72, 66], ⟨24, true, (316043/1000000)⟩⟩, ⟨.polynomial 47, [5, 73, 25], ⟨34, true, (390377/1000000)⟩⟩, ⟨.polynomial 49, [75, 10, 29], ⟨14, true, (412993/1000000)⟩⟩, ⟨.polynomial 50, [75, 29, 9], ⟨48, true, (89873/250000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (89873/250000)⟩, ⟨14, true, (412993/1000000)⟩, ⟨34, true, (390377/1000000)⟩, ⟨24, true, (316043/1000000)⟩, ⟨249, true, (728011/1000000)⟩, ⟨124, true, (70439/100000)⟩, ⟨35, true, (349589/500000)⟩, ⟨237, true, (135353/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [12, 72, 11], ⟨17, true, (325913/1000000)⟩⟩, ⟨.polynomial 52, [8, 70, 65], ⟨235, true, (321353/1000000)⟩⟩, ⟨.polynomial 53, [19, 16, 65], ⟨123, true, (340881/1000000)⟩⟩, ⟨.polynomial 55, [17, 35, 14], ⟨127, true, (76499/250000)⟩⟩, ⟨.polynomial 56, [63, 14, 61], ⟨468, true, (15587/50000)⟩⟩, ⟨.polynomial 3, [86, 79, 85, 41, 61], ⟨28, true, (104971/1000000)⟩⟩, ⟨.polynomial 4, [8, 81, 12, 83, 60], ⟨36, true, (148177/1000000)⟩⟩, ⟨.polynomial 5, [84, 81, 7, 82, 61], ⟨68, true, (143273/1000000)⟩⟩]
def state42 : List Endpoint := [⟨68, true, (143273/1000000)⟩, ⟨36, true, (148177/1000000)⟩, ⟨28, true, (104971/1000000)⟩, ⟨468, true, (15587/50000)⟩, ⟨127, true, (76499/250000)⟩, ⟨123, true, (340881/1000000)⟩, ⟨235, true, (321353/1000000)⟩, ⟨17, true, (325913/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [5, 30, 79, 13, 51], ⟨234, true, (1137/8000)⟩⟩, ⟨.polynomial 6, [14, 77, 33, 44, 54], ⟨126, true, (26663/250000)⟩⟩, ⟨.polynomial 7, [91, 44, 16, 81, 60], ⟨38, true, (49221/500000)⟩⟩, ⟨.polynomial 8, [8, 77, 82, 78, 62], ⟨138, true, (119833/1000000)⟩⟩, ⟨.polynomial 59, [17, 71, 82, 43, 58], ⟨147, true, (159759/1000000)⟩⟩, ⟨.polynomial 9, [83, 29, 17, 72, 59], ⟨479, true, (6853/40000)⟩⟩, ⟨.polynomial 10, [93, 47, 87, 19, 67], ⟨129, true, (99621/1000000)⟩⟩, ⟨.polynomial 66, [82, 36, 78, 48, 28], ⟨139, true, (124697/1000000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (124697/1000000)⟩, ⟨129, true, (99621/1000000)⟩, ⟨479, true, (6853/40000)⟩, ⟨147, true, (159759/1000000)⟩, ⟨138, true, (119833/1000000)⟩, ⟨38, true, (49221/500000)⟩, ⟨126, true, (26663/250000)⟩, ⟨234, true, (1137/8000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 15, [20, 74, 1, 76, 60], ⟨149, true, (102219/1000000)⟩⟩, ⟨.polynomial 60, [7, 93, 28, 20, 13, 94, 70], ⟨267, true, (47421/500000)⟩⟩, ⟨.polynomial 17, [37, 9, 80, 23, 2, 88, 63], ⟨137, true, (52453/500000)⟩⟩, ⟨.polynomial 18, [86, 87, 82, 23, 42, 4, 67], ⟨146, true, (95823/500000)⟩⟩, ⟨.polynomial 20, [92, 54, 77, 26, 12, 84, 59], ⟨78, true, (70377/500000)⟩⟩, ⟨.polynomial 21, [47, 84, 96, 88, 98, 86, 76], ⟨456, true, (197791/1000000)⟩⟩, ⟨.polynomial 22, [97, 3, 94, 87, 47, 85, 77], ⟨567, true, (65711/500000)⟩⟩, ⟨.polynomial 62, [49, 38, 84, 31, 23, 87, 75], ⟨347, true, (100953/1000000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (100953/1000000)⟩, ⟨567, true, (65711/500000)⟩, ⟨456, true, (197791/1000000)⟩, ⟨78, true, (70377/500000)⟩, ⟨146, true, (95823/500000)⟩, ⟨137, true, (52453/500000)⟩, ⟨267, true, (47421/500000)⟩, ⟨149, true, (102219/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨347, true, (100953/1000000)⟩, ⟨567, true, (65711/500000)⟩, ⟨456, true, (197791/1000000)⟩, ⟨78, true, (70377/500000)⟩, ⟨146, true, (95823/500000)⟩, ⟨267, true, (47421/500000)⟩, ⟨149, true, (102219/1000000)⟩, ⟨139, true, (124697/1000000)⟩, ⟨129, true, (99621/1000000)⟩, ⟨479, true, (6853/40000)⟩, ⟨147, true, (159759/1000000)⟩, ⟨138, true, (119833/1000000)⟩, ⟨38, true, (49221/500000)⟩, ⟨126, true, (26663/250000)⟩, ⟨36, true, (148177/1000000)⟩, ⟨28, true, (104971/1000000)⟩, ⟨468, true, (15587/50000)⟩, ⟨235, true, (321353/1000000)⟩, ⟨17, true, (325913/1000000)⟩, ⟨14, true, (412993/1000000)⟩, ⟨24, true, (316043/1000000)⟩, ⟨249, true, (728011/1000000)⟩, ⟨124, true, (70439/100000)⟩, ⟨35, true, (349589/500000)⟩, ⟨237, true, (135353/1000000)⟩, ⟨37, true, (98219/500000)⟩, ⟨167, true, (5227/50000)⟩, ⟨16, true, (128373/1000000)⟩, ⟨469, true, (116433/500000)⟩, ⟨236, true, (141231/1000000)⟩, ⟨679, true, (128161/1000000)⟩, ⟨169, true, (48177/500000)⟩, ⟨358, true, (6117/62500)⟩, ⟨568, false, (625443/1000000)⟩, ⟨356, false, (310647/500000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 22, 23, 25, 27, 28, 29, 30, 31, 32, 35, 36, 40, 41, 42, 45, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 25, [23, 50, 32, 65, 12, 1, 45], ⟨367, true, (99331/1000000)⟩⟩, ⟨.polynomial 63, [21, 32, 20, 62, 73, 29, 43], ⟨69, true, (103271/1000000)⟩⟩, ⟨.polynomial 29, [27, 71, 2], ⟨34, true, (390391/1000000)⟩⟩, ⟨.polynomial 30, [73, 71, 5], ⟨45, true, (383791/1000000)⟩⟩, ⟨.polynomial 33, [72, 69, 5], ⟨57, true, (158711/500000)⟩⟩, ⟨.polynomial 34, [70, 3, 35], ⟨79, true, (20277/62500)⟩⟩, ⟨.polynomial 35, [35, 19, 62], ⟨123, true, (340883/1000000)⟩⟩, ⟨.polynomial 64, [70, 12, 59], ⟨246, true, (140421/500000)⟩⟩]
def state45 : List Endpoint := [⟨246, true, (140421/500000)⟩, ⟨123, true, (340883/1000000)⟩, ⟨79, true, (20277/62500)⟩, ⟨57, true, (158711/500000)⟩, ⟨45, true, (383791/1000000)⟩, ⟨34, true, (390391/1000000)⟩, ⟨69, true, (103271/1000000)⟩, ⟨367, true, (99331/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 37, [21, 13, 34], ⟨127, true, (153017/500000)⟩⟩, ⟨.polynomial 65, [14, 70, 39], ⟨279, true, (316003/1000000)⟩⟩, ⟨.polynomial 38, [10, 9, 62], ⟨346, true, (73321/250000)⟩⟩, ⟨.polynomial 39, [11, 66, 20], ⟨349, true, (182639/500000)⟩⟩, ⟨.polynomial 40, [69, 11, 13], ⟨356, true, (323753/1000000)⟩⟩, ⟨.polynomial 42, [29, 54], ⟨248, true, (30559/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 1, 82, 28, 80, 21, 65], ⟨169, true, (96363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [64, 72, 10, 40, 82, 47], ⟨578, true, (2727/25000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (2727/25000)⟩, ⟨169, true, (96363/1000000)⟩, ⟨248, true, (30559/200000)⟩, ⟨356, true, (323753/1000000)⟩, ⟨349, true, (182639/500000)⟩, ⟨346, true, (73321/250000)⟩, ⟨279, true, (316003/1000000)⟩, ⟨127, true, (153017/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 73, 11, 41, 82, 23, 67], ⟨179, true, (104479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 73, 44, 31, 11, 72, 0], ⟨679, true, (32047/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [65, 20, 86, 88, 15, 41], ⟨36, true, (148179/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [54, 45, 84, 46, 92, 12, 43], ⟨236, true, (141291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 76, 33, 0, 41, 8, 26], ⟨469, true, (232909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 31, 12, 84, 85, 80, 32], ⟨378, true, (95847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [63, 74, 27, 85, 43, 1], ⟨479, true, (171333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [63, 2, 84, 15, 45, 31], ⟨126, true, (106659/1000000)⟩⟩]
def state47 : List Endpoint := [⟨126, true, (106659/1000000)⟩, ⟨479, true, (171333/1000000)⟩, ⟨378, true, (95847/1000000)⟩, ⟨469, true, (232909/1000000)⟩, ⟨236, true, (141291/1000000)⟩, ⟨36, true, (148179/1000000)⟩, ⟨679, true, (32047/250000)⟩, ⟨179, true, (104479/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [64, 3, 85, 16, 66, 30], ⟨146, false, (4699/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [65, 2, 15, 88, 65], ⟨279, false, (306081/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 87, 31, 98, 44, 92], ⟨16, true, (2006/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 4, 82, 27, 83, 31, 12], ⟨167, true, (3267/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [62, 29, 27, 85, 87, 82, 44], ⟨478, true, (62871/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [65, 79, 0, 81, 49, 100, 44], ⟨27, true, (65023/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 80, 14, 31, 53, 11, 42], ⟨37, true, (98221/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [64, 81, 15, 32, 48, 11, 95], ⟨237, true, (135377/1000000)⟩⟩]
def state48 : List Endpoint := [⟨237, true, (135377/1000000)⟩, ⟨37, true, (98221/500000)⟩, ⟨27, true, (65023/500000)⟩, ⟨478, true, (62871/500000)⟩, ⟨167, true, (3267/31250)⟩, ⟨16, true, (2006/15625)⟩, ⟨279, false, (306081/500000)⟩, ⟨146, false, (4699/10000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨237, true, (135377/1000000)⟩, ⟨37, true, (98221/500000)⟩, ⟨27, true, (65023/500000)⟩, ⟨478, true, (62871/500000)⟩, ⟨167, true, (3267/31250)⟩, ⟨16, true, (2006/15625)⟩, ⟨146, false, (4699/10000)⟩, ⟨126, true, (106659/1000000)⟩, ⟨378, true, (95847/1000000)⟩, ⟨469, true, (232909/1000000)⟩, ⟨236, true, (141291/1000000)⟩, ⟨679, true, (32047/250000)⟩, ⟨179, true, (104479/1000000)⟩, ⟨169, true, (96363/1000000)⟩, ⟨248, true, (30559/200000)⟩, ⟨346, true, (73321/250000)⟩, ⟨57, true, (158711/500000)⟩, ⟨45, true, (383791/1000000)⟩, ⟨367, true, (99331/1000000)⟩, ⟨347, true, (100953/1000000)⟩, ⟨78, true, (70377/500000)⟩, ⟨146, true, (95823/500000)⟩, ⟨267, true, (47421/500000)⟩, ⟨149, true, (102219/1000000)⟩, ⟨38, true, (49221/500000)⟩, ⟨28, true, (104971/1000000)⟩, ⟨358, true, (6117/62500)⟩, ⟨568, false, (625443/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨128, false, (52125441647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1716414998749/2510000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (128095749/251000000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 21, 27, 28, 31, 32, 35, 36, 37, 38, 44, 47, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 43, [57, 18], ⟨35, true, (699181/1000000)⟩⟩, ⟨.polynomial 44, [46, 5], ⟨124, true, (352197/500000)⟩⟩, ⟨.polynomial 45, [47, 13], ⟨249, true, (364019/500000)⟩⟩, ⟨.polynomial 46, [5, 64, 58], ⟨24, true, (158023/500000)⟩⟩, ⟨.polynomial 47, [5, 65, 23], ⟨34, true, (78079/200000)⟩⟩, ⟨.polynomial 49, [67, 10, 26], ⟨14, true, (41303/100000)⟩⟩, ⟨.polynomial 50, [67, 26, 9], ⟨48, true, (44937/125000)⟩⟩, ⟨.polynomial 51, [12, 64, 11], ⟨17, true, (40741/125000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (40741/125000)⟩, ⟨48, true, (44937/125000)⟩, ⟨14, true, (41303/100000)⟩, ⟨34, true, (78079/200000)⟩, ⟨24, true, (158023/500000)⟩, ⟨249, true, (364019/500000)⟩, ⟨124, true, (352197/500000)⟩, ⟨35, true, (699181/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [8, 62, 58], ⟨235, true, (321377/1000000)⟩⟩, ⟨.polynomial 53, [19, 16, 58], ⟨123, true, (6819/20000)⟩⟩, ⟨.polynomial 55, [17, 32, 14], ⟨127, true, (61209/200000)⟩⟩, ⟨.polynomial 56, [56, 14, 54], ⟨468, true, (155871/500000)⟩⟩, ⟨.polynomial 4, [7, 72, 11, 74, 52], ⟨36, true, (7409/50000)⟩⟩, ⟨.polynomial 58, [3, 27, 69, 11, 44], ⟨234, true, (142141/1000000)⟩⟩, ⟨.polynomial 9, [69, 23, 11, 59, 48], ⟨479, true, (85669/500000)⟩⟩, ⟨.polynomial 10, [79, 38, 73, 13, 54], ⟨129, true, (99623/1000000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (99623/1000000)⟩, ⟨479, true, (85669/500000)⟩, ⟨234, true, (142141/1000000)⟩, ⟨36, true, (7409/50000)⟩, ⟨468, true, (155871/500000)⟩, ⟨127, true, (61209/200000)⟩, ⟨123, true, (6819/20000)⟩, ⟨235, true, (321377/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [68, 29, 65, 39, 22], ⟨139, true, (124721/1000000)⟩⟩, ⟨.polynomial 15, [14, 61, 1, 63, 49], ⟨149, true, (51111/500000)⟩⟩, ⟨.polynomial 60, [25, 79, 22, 14, 7, 80, 57], ⟨267, true, (94851/1000000)⟩⟩, ⟨.polynomial 17, [31, 5, 67, 17, 2, 74, 52], ⟨137, true, (26229/250000)⟩⟩, ⟨.polynomial 18, [72, 73, 69, 17, 35, 4, 56], ⟨146, true, (47913/250000)⟩⟩, ⟨.polynomial 21, [38, 70, 81, 73, 83, 72, 62], ⟨456, true, (6181/31250)⟩⟩, ⟨.polynomial 22, [82, 2, 79, 73, 38, 71, 63], ⟨567, true, (5257/40000)⟩⟩, ⟨.polynomial 62, [40, 31, 70, 24, 16, 73, 61], ⟨347, true, (25239/250000)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (25239/250000)⟩, ⟨567, true, (5257/40000)⟩, ⟨456, true, (6181/31250)⟩, ⟨146, true, (47913/250000)⟩, ⟨137, true, (26229/250000)⟩, ⟨267, true, (94851/1000000)⟩, ⟨149, true, (51111/500000)⟩, ⟨139, true, (124721/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [20, 37, 18, 77, 88, 33, 59], ⟨69, true, (103283/1000000)⟩⟩, ⟨.polynomial 29, [26, 86, 1], ⟨34, true, (195199/500000)⟩⟩, ⟨.polynomial 33, [86, 83, 3], ⟨57, true, (12697/40000)⟩⟩, ⟨.polynomial 34, [84, 2, 38], ⟨79, true, (324471/1000000)⟩⟩, ⟨.polynomial 64, [83, 9, 73], ⟨246, true, (280851/1000000)⟩⟩, ⟨.polynomial 65, [10, 82, 40], ⟨279, true, (316039/1000000)⟩⟩, ⟨.polynomial 38, [6, 48, 75], ⟨346, true, (293287/1000000)⟩⟩, ⟨.polynomial 39, [7, 79, 16], ⟨349, true, (182647/500000)⟩⟩]
def state52 : List Endpoint := [⟨349, true, (182647/500000)⟩, ⟨346, true, (293287/1000000)⟩, ⟨279, true, (316039/1000000)⟩, ⟨246, true, (280851/1000000)⟩, ⟨79, true, (324471/1000000)⟩, ⟨57, true, (12697/40000)⟩, ⟨34, true, (195199/500000)⟩, ⟨69, true, (103283/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [82, 50, 9], ⟨356, true, (80939/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 0, 93, 20, 91, 16, 77], ⟨169, true, (19273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [76, 84, 7, 35, 93, 60], ⟨578, true, (109081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 85, 8, 36, 93, 18, 79], ⟨179, true, (104487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 85, 41, 23, 8, 84, 0], ⟨679, true, (25639/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [77, 15, 97, 99, 11, 36], ⟨36, true, (148181/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [66, 42, 95, 43, 103, 28, 38], ⟨236, true, (141307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 88, 46, 0, 36, 7, 21], ⟨469, true, (5823/25000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (5823/25000)⟩, ⟨236, true, (141307/1000000)⟩, ⟨36, true, (148181/1000000)⟩, ⟨679, true, (25639/200000)⟩, ⟨179, true, (104487/1000000)⟩, ⟨578, true, (109081/1000000)⟩, ⟨169, true, (19273/200000)⟩, ⟨356, true, (80939/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨469, true, (5823/25000)⟩, ⟨236, true, (141307/1000000)⟩, ⟨36, true, (148181/1000000)⟩, ⟨679, true, (25639/200000)⟩, ⟨578, true, (109081/1000000)⟩, ⟨169, true, (19273/200000)⟩, ⟨356, true, (80939/250000)⟩, ⟨346, true, (293287/1000000)⟩, ⟨279, true, (316039/1000000)⟩, ⟨246, true, (280851/1000000)⟩, ⟨57, true, (12697/40000)⟩, ⟨347, true, (25239/250000)⟩, ⟨567, true, (5257/40000)⟩, ⟨146, true, (47913/250000)⟩, ⟨267, true, (94851/1000000)⟩, ⟨149, true, (51111/500000)⟩, ⟨129, true, (99623/1000000)⟩, ⟨468, true, (155871/500000)⟩, ⟨235, true, (321377/1000000)⟩, ⟨17, true, (40741/125000)⟩, ⟨24, true, (158023/500000)⟩, ⟨249, true, (364019/500000)⟩, ⟨124, true, (352197/500000)⟩, ⟨35, true, (699181/1000000)⟩, ⟨478, true, (62871/500000)⟩, ⟨38, true, (49221/500000)⟩, ⟨28, true, (104971/1000000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (1636485478811/3137500000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (127893071/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 16, 17, 19, 21, 22, 24, 28, 31, 32, 36, 37, 38, 39, 43, 64, 65, 67, 68, 69, 70, 73, 74, 75, 76, 79, 81, 82, 83, 84, 85, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [32, 40, 14, 47, 21, 0], ⟨479, true, (8567/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [32, 1, 46, 10, 23, 17], ⟨126, true, (106661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [33, 2, 47, 11, 35, 17], ⟨146, false, (469889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [34, 2, 11, 50, 34], ⟨279, false, (122431/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 7, 49, 18, 60, 23, 54], ⟨16, true, (64193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [35, 4, 46, 16, 47, 18, 10], ⟨167, true, (20909/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [35, 44, 30, 46, 26, 61, 32], ⟨27, true, (130047/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [34, 45, 11, 19, 30, 9, 32], ⟨37, true, (196443/1000000)⟩⟩]
def state54 : List Endpoint := [⟨37, true, (196443/1000000)⟩, ⟨27, true, (130047/1000000)⟩, ⟨167, true, (20909/200000)⟩, ⟨16, true, (64193/500000)⟩, ⟨279, false, (122431/200000)⟩, ⟨146, false, (469889/1000000)⟩, ⟨126, true, (106661/1000000)⟩, ⟨479, true, (8567/50000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [35, 46, 12, 20, 26, 9, 56], ⟨237, true, (135383/1000000)⟩⟩, ⟨.polynomial 45, [49, 12], ⟨249, true, (145609/200000)⟩⟩, ⟨.polynomial 46, [3, 63, 57], ⟨24, true, (316047/1000000)⟩⟩, ⟨.polynomial 49, [65, 6, 24], ⟨14, true, (206519/500000)⟩⟩, ⟨.polynomial 51, [7, 61, 6], ⟨17, true, (325931/1000000)⟩⟩, ⟨.polynomial 52, [4, 59, 56], ⟨235, true, (321383/1000000)⟩⟩, ⟨.polynomial 53, [15, 12, 56], ⟨123, true, (42621/125000)⟩⟩, ⟨.polynomial 55, [13, 29, 9], ⟨127, true, (306057/1000000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (306057/1000000)⟩, ⟨123, true, (42621/125000)⟩, ⟨235, true, (321383/1000000)⟩, ⟨17, true, (325931/1000000)⟩, ⟨14, true, (206519/500000)⟩, ⟨24, true, (316047/1000000)⟩, ⟨249, true, (145609/200000)⟩, ⟨237, true, (135383/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 9, [63, 16, 6, 56, 48], ⟨479, true, (171341/1000000)⟩⟩, ⟨.polynomial 66, [61, 22, 59, 32, 14], ⟨139, true, (124727/1000000)⟩⟩, ⟨.polynomial 60, [16, 71, 12, 7, 2, 72, 53], ⟨267, true, (94853/1000000)⟩⟩, ⟨.polynomial 18, [63, 64, 61, 9, 26, 35, 53], ⟨146, true, (191653/1000000)⟩⟩, ⟨.polynomial 63, [9, 25, 8, 65, 76, 20, 53], ⟨69, true, (51643/500000)⟩⟩, ⟨.polynomial 34, [70, 0, 24], ⟨79, true, (324481/1000000)⟩⟩, ⟨.polynomial 67, [69, 53, 5], ⟨279, false, (306077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 29, 75, 25, 73, 5, 62], ⟨169, true, (48183/500000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (48183/500000)⟩, ⟨279, false, (306077/500000)⟩, ⟨79, true, (324481/1000000)⟩, ⟨69, true, (51643/500000)⟩, ⟨146, true, (191653/1000000)⟩, ⟨267, true, (94853/1000000)⟩, ⟨139, true, (124727/1000000)⟩, ⟨479, true, (171341/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨169, true, (48183/500000)⟩, ⟨279, false, (306077/500000)⟩, ⟨79, true, (324481/1000000)⟩, ⟨146, true, (191653/1000000)⟩, ⟨267, true, (94853/1000000)⟩, ⟨139, true, (124727/1000000)⟩, ⟨479, true, (171341/1000000)⟩, ⟨123, true, (42621/125000)⟩, ⟨235, true, (321383/1000000)⟩, ⟨17, true, (325931/1000000)⟩, ⟨237, true, (135383/1000000)⟩, ⟨37, true, (196443/1000000)⟩, ⟨167, true, (20909/200000)⟩, ⟨16, true, (64193/500000)⟩, ⟨126, true, (106661/1000000)⟩, ⟨36, true, (148181/1000000)⟩, ⟨578, true, (109081/1000000)⟩, ⟨57, true, (12697/40000)⟩, ⟨347, true, (25239/250000)⟩, ⟨567, true, (5257/40000)⟩, ⟨468, true, (155871/500000)⟩, ⟨35, true, (699181/1000000)⟩, ⟨568, false, (625443/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨349, false, (51915619201/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 15, 16, 18, 19, 22, 26, 28, 34, 35, 36, 41, 47, 51, 52, 54, 60, 61, 62, 63, 64, 65, 66, 67, 69, 72, 73, 74, 75, 78, 80, 81] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [26, 32, 17, 11, 36, 5, 28], ⟨179, true, (10449/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [26, 32, 14, 16, 3, 31, 0], ⟨679, true, (64099/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [25, 14, 37, 15, 42, 9, 12], ⟨236, true, (2208/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [4, 1, 36, 7, 42, 12, 39], ⟨16, true, (128387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [28, 10, 34, 22, 35, 7, 4], ⟨167, true, (52273/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [27, 32, 21, 24, 13, 2, 39], ⟨237, true, (27077/200000)⟩⟩, ⟨.polynomial 45, [35, 4], ⟨249, true, (45503/62500)⟩⟩, ⟨.polynomial 48, [22, 3, 38], ⟨13, true, (11549/31250)⟩⟩]
def state57 : List Endpoint := [⟨13, true, (11549/31250)⟩, ⟨249, true, (45503/62500)⟩, ⟨237, true, (27077/200000)⟩, ⟨167, true, (52273/500000)⟩, ⟨16, true, (128387/1000000)⟩, ⟨236, true, (2208/15625)⟩, ⟨679, true, (64099/500000)⟩, ⟨179, true, (10449/100000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨13, true, (11549/31250)⟩, ⟨249, true, (45503/62500)⟩, ⟨237, true, (27077/200000)⟩, ⟨167, true, (52273/500000)⟩, ⟨16, true, (128387/1000000)⟩, ⟨236, true, (2208/15625)⟩, ⟨126, true, (106661/1000000)⟩, ⟨468, true, (155871/500000)⟩, ⟨35, true, (699181/1000000)⟩, ⟨17, false, (294981/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 22, 28, 29, 31, 35, 39, 43, 45, 46, 48] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [5, 6, 11], ⟨123, true, (340973/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [10, 4, 13, 5, 16, 0, 3], ⟨236, true, (141313/1000000)⟩⟩, ⟨.polynomial 53, [0, 8, 13], ⟨123, true, (170487/500000)⟩⟩]
def state58 : List Endpoint := [⟨123, true, (170487/500000)⟩, ⟨236, true, (141313/1000000)⟩, ⟨123, true, (340973/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-699181/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-11549/31250),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-170487/500000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-45503/62500),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-155871/500000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (699181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((699181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (11549/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((11549/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨123, true, (170487/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((170487/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (45503/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((45503/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (155871/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((155871/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(224289/500000)), ((31/251),(243737/500000)), ((277469/500000),(220/251)), ((505423/1000000),(220/251)), ((505423/1000000),(220/251)), ((545149/1000000),(220/251)), ((43301/200000),(235599/500000)), ((37399/125000),(110777/200000)), ((115879/250000),(156699/200000)), ((266419/1000000),(83581/125000)), ((741857/1000000),1), ((31/251),(29913/62500)), ((31/251),(417213/1000000)), ((798071/1000000),1)]

def box0 : Box := [((31/251),(112173/250000)), ((31/251),(243737/500000)), ((554871/1000000),(220/251)), ((505423/1000000),(220/251)), ((50501/100000),(220/251)), ((545149/1000000),(220/251)), ((43301/200000),(119073/250000)), ((299103/1000000),(110777/200000)), ((115879/250000),(156699/200000)), ((265537/1000000),(83581/125000)), ((741829/1000000),1), ((31/251),(29913/62500)), ((31/251),(417453/1000000)), ((798071/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(554871/1000000)⟩, ⟨1,5,true,(545149/1000000)⟩, ⟨2,10,true,(741829/1000000)⟩, ⟨3,1,false,(243737/500000)⟩, ⟨4,12,false,(417453/1000000)⟩, ⟨4,13,true,(798071/1000000)⟩, ⟨5,3,true,(505423/1000000)⟩, ⟨5,11,false,(29913/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(224289/500000)), ((31/251),(243737/500000)), ((277469/500000),(220/251)), ((505423/1000000),(220/251)), ((505423/1000000),(220/251)), ((545149/1000000),(220/251)), ((43301/200000),(471287/1000000)), ((37399/125000),(110777/200000)), ((115879/250000),(156699/200000)), ((66601/250000),(83581/125000)), ((741857/1000000),1), ((31/251),(29913/62500)), ((31/251),(417213/1000000)), ((798071/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,false,(471287/1000000)⟩, ⟨7,9,true,(66601/250000)⟩, ⟨8,0,false,(224289/500000)⟩, ⟨8,7,true,(37399/125000)⟩, ⟨9,4,true,(505423/1000000)⟩, ⟨0,2,true,(277469/500000)⟩, ⟨2,10,true,(741857/1000000)⟩, ⟨4,12,false,(417213/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨6,6,false,(235599/500000)⟩, ⟨7,9,true,(266419/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  exact coordinate_bounds p hbox hs hstate58


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmppp
