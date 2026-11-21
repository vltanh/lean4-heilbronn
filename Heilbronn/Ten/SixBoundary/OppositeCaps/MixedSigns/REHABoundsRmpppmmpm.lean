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

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmpm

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb15 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (5,0,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (9,2,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,9⟩) ht19
      (by decide : Plucker.infer ⟨0,2,4,7,9⟩ tb19 = some (Bracket.fact (0,7,9) true))
  let tb20 := (Bracket.fact (0,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,9) false (142668919/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((142668919/251000000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,4) true (26266112273/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26266112273/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (3015767497713/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((3015767497713/5500000000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (1,[37, 139]), (-1,[39, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 3 5 7
def clause : Clause := [[(1,[35, 179]), (-1,[357, 19]), (-1,[57, 139]), (-1,[37, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 75, 59], ⟨369, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [13, 69, 61], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [7, 54, 50], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [86, 60, 82, 77, 19], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 4, [82, 72, 81, 75, 19], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 5, [76, 71, 74, 73, 20], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [89, 45, 83, 60, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [0, 48, 80, 49, 26], ⟨389, true, (102399/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (102399/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨568, false, (138099/200000)⟩, ⟨369, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 41, 81, 45, 10], ⟨37, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [86, 40, 74, 54, 24], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 10, [76, 41, 75, 42, 25], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [64, 49, 60, 55, 18], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 12, [82, 60, 75, 64, 9], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [6, 45, 79, 55, 26], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [83, 3, 71, 46, 26], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 15, [88, 42, 77, 5, 17], ⟨59, true, (10839/100000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (10839/100000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨37, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 43, 63, 47, 16], ⟨259, true, (19549/200000)⟩⟩, ⟨.polynomial 17, [43, 100, 63, 94, 0, 12, 33], ⟨256, true, (20507/200000)⟩⟩, ⟨.polynomial 18, [74, 89, 56, 100, 67, 96, 32], ⟨236, true, (6491/62500)⟩⟩, ⟨.polynomial 19, [62, 3, 52, 91, 60, 86, 37], ⟨479, true, (27339/250000)⟩⟩, ⟨.polynomial 20, [92, 58, 88, 64, 91, 60, 37], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 21, [89, 58, 82, 61, 88, 59, 38], ⟨567, true, (14257/125000)⟩⟩, ⟨.polynomial 22, [88, 55, 11, 13, 6, 56, 32], ⟨357, true, (6313/62500)⟩⟩, ⟨.polynomial 23, [84, 15, 47, 96, 17, 56, 22], ⟨78, true, (132033/1000000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (132033/1000000)⟩, ⟨357, true, (6313/62500)⟩, ⟨567, true, (14257/125000)⟩, ⟨456, true, (40647/250000)⟩, ⟨479, true, (27339/250000)⟩, ⟨236, true, (6491/62500)⟩, ⟨256, true, (20507/200000)⟩, ⟨259, true, (19549/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1, 86, 91, 60, 15, 51, 42], ⟨179, true, (113441/1000000)⟩⟩, ⟨.polynomial 25, [102, 49, 11, 86, 18, 3, 37], ⟨367, true, (96653/1000000)⟩⟩, ⟨.polynomial 26, [103, 50, 3, 20, 93, 61, 24], ⟨37, true, (150233/1000000)⟩⟩, ⟨.polynomial 27, [107, 95, 9], ⟨25, true, (57707/200000)⟩⟩, ⟨.polynomial 28, [1, 98, 71], ⟨34, true, (336233/1000000)⟩⟩, ⟨.polynomial 29, [100, 97, 8], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 30, [101, 94, 18], ⟨14, true, (345429/1000000)⟩⟩, ⟨.polynomial 31, [101, 7, 59], ⟨48, true, (318033/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (318033/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (336233/1000000)⟩, ⟨25, true, (57707/200000)⟩, ⟨37, true, (150233/1000000)⟩, ⟨367, true, (96653/1000000)⟩, ⟨179, true, (113441/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [100, 93, 10], ⟨57, true, (37507/125000)⟩⟩, ⟨.polynomial 33, [88, 83, 10], ⟨235, true, (8969/31250)⟩⟩, ⟨.polynomial 34, [15, 83, 72], ⟨123, true, (4529/15625)⟩⟩, ⟨.polynomial 35, [72, 68, 10], ⟨139, true, (299441/1000000)⟩⟩, ⟨.polynomial 36, [10, 69, 59], ⟨369, true, (282653/1000000)⟩⟩, ⟨.polynomial 37, [85, 40], ⟨279, true, (123981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [60, 90, 108, 25, 22, 21, 69], ⟨579, true, (95713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [60, 21, 107, 119, 101, 86, 66], ⟨169, true, (118069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (118069/1000000)⟩, ⟨579, true, (95713/1000000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨369, true, (282653/1000000)⟩, ⟨139, true, (299441/1000000)⟩, ⟨123, true, (4529/15625)⟩, ⟨235, true, (8969/31250)⟩, ⟨57, true, (37507/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, true, (118069/1000000)⟩, ⟨579, true, (95713/1000000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨369, true, (282653/1000000)⟩, ⟨139, true, (299441/1000000)⟩, ⟨123, true, (4529/15625)⟩, ⟨235, true, (8969/31250)⟩, ⟨57, true, (37507/125000)⟩, ⟨48, true, (318033/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (336233/1000000)⟩, ⟨25, true, (57707/200000)⟩, ⟨37, true, (150233/1000000)⟩, ⟨367, true, (96653/1000000)⟩, ⟨78, true, (132033/1000000)⟩, ⟨357, true, (6313/62500)⟩, ⟨479, true, (27339/250000)⟩, ⟨59, true, (10839/100000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨389, true, (102399/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (131667/1000000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 24, 25, 26, 29, 30, 32, 33, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 69, 70, 71, 72, 73, 77, 78, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 97, 98, 99, 101, 102, 103, 104, 106, 108, 110, 111, 117, 119, 120, 121, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [46, 63, 72, 83, 7, 66, 1], ⟨567, true, (64289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [45, 17, 8, 14, 75, 5, 52], ⟨179, true, (20459/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [45, 60, 78, 27, 20, 24, 53], ⟨569, true, (9759/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [45, 6, 75, 28, 13, 65, 57], ⟨456, true, (45613/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [46, 60, 75, 17, 47, 42], ⟨17, false, (109261/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [47, 61, 76, 18, 82, 25, 26], ⟨578, true, (165283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [47, 2, 84, 86, 17, 87], ⟨36, true, (138857/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [48, 3, 85, 87, 15, 84], ⟨68, true, (34101/250000)⟩⟩]
def state5 : List Endpoint := [⟨68, true, (34101/250000)⟩, ⟨36, true, (138857/1000000)⟩, ⟨578, true, (165283/1000000)⟩, ⟨17, false, (109261/200000)⟩, ⟨456, true, (45613/250000)⟩, ⟨569, true, (9759/100000)⟩, ⟨179, true, (20459/125000)⟩, ⟨567, true, (64289/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [49, 4, 86, 88, 50, 67, 30], ⟨369, false, (22773/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [50, 5, 87, 89, 49, 37], ⟨468, false, (122677/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [51, 6, 88, 90, 49, 65], ⟨568, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [52, 7, 89, 91, 48, 30, 32], ⟨689, false, (12229/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 6, 27, 19, 97, 18, 81], ⟨237, true, (7639/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [8, 63, 86, 89, 98, 18, 0], ⟨236, true, (65743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [49, 30, 80, 1, 77, 17, 11], ⟨679, true, (7323/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 32, 17, 82, 84, 75, 38], ⟨378, true, (93997/1000000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (93997/1000000)⟩, ⟨679, true, (7323/62500)⟩, ⟨236, true, (65743/500000)⟩, ⟨237, true, (7639/62500)⟩, ⟨689, false, (12229/20000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨369, false, (22773/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [7, 1, 72, 30, 76, 68, 35], ⟨478, true, (31457/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [6, 66, 11, 16, 29, 100, 43], ⟨27, true, (25001/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [7, 67, 12, 17, 99, 11, 42], ⟨37, true, (12287/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [8, 68, 13, 18, 96, 11], ⟨78, true, (138743/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [9, 69, 14, 19, 26, 6, 89], ⟨237, true, (65939/500000)⟩⟩, ⟨.polynomial 38, [89, 51], ⟨249, true, (194163/500000)⟩⟩, ⟨.polynomial 39, [95, 36], ⟨35, true, (696503/1000000)⟩⟩, ⟨.polynomial 40, [96, 37], ⟨39, true, (696503/1000000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (696503/1000000)⟩, ⟨35, true, (696503/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨237, true, (65939/500000)⟩, ⟨78, true, (138743/1000000)⟩, ⟨37, true, (12287/62500)⟩, ⟨27, true, (25001/200000)⟩, ⟨478, true, (31457/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨39, true, (696503/1000000)⟩, ⟨35, true, (696503/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨237, true, (65939/500000)⟩, ⟨78, true, (138743/1000000)⟩, ⟨37, true, (12287/62500)⟩, ⟨27, true, (25001/200000)⟩, ⟨478, true, (31457/250000)⟩, ⟨378, true, (93997/1000000)⟩, ⟨679, true, (7323/62500)⟩, ⟨236, true, (65743/500000)⟩, ⟨689, false, (12229/20000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨369, false, (22773/40000)⟩, ⟨456, true, (45613/250000)⟩, ⟨569, true, (9759/100000)⟩, ⟨179, true, (20459/125000)⟩, ⟨567, true, (64289/500000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨389, true, (102399/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 20, 21, 22, 23, 24, 26, 33, 42, 47, 48, 51, 53, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [6, 69, 59], ⟨24, true, (62201/200000)⟩⟩, ⟨.polynomial 42, [37, 6, 49], ⟨79, false, (274869/500000)⟩⟩, ⟨.polynomial 43, [72, 70, 17], ⟨45, true, (92113/250000)⟩⟩, ⟨.polynomial 44, [72, 7, 10], ⟨48, true, (357571/1000000)⟩⟩, ⟨.polynomial 45, [72, 67, 22], ⟨57, true, (157289/500000)⟩⟩, ⟨.polynomial 46, [68, 67, 14], ⟨79, true, (4737/15625)⟩⟩, ⟨.polynomial 47, [16, 63, 56], ⟨123, true, (158743/500000)⟩⟩, ⟨.polynomial 48, [10, 27, 55], ⟨239, true, (348859/1000000)⟩⟩]
def state8 : List Endpoint := [⟨239, true, (348859/1000000)⟩, ⟨123, true, (158743/500000)⟩, ⟨79, true, (4737/15625)⟩, ⟨57, true, (157289/500000)⟩, ⟨48, true, (357571/1000000)⟩, ⟨45, true, (92113/250000)⟩, ⟨79, false, (274869/500000)⟩, ⟨24, true, (62201/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [65, 63, 27], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 50, [58, 57, 26], ⟨139, true, (43709/125000)⟩⟩, ⟨.polynomial 51, [55, 17, 53], ⟨468, true, (77957/250000)⟩⟩, ⟨.polynomial 3, [85, 72, 82, 35, 47], ⟨28, true, (109207/1000000)⟩⟩, ⟨.polynomial 52, [17, 74, 12, 75, 10], ⟨36, true, (75543/500000)⟩⟩, ⟨.polynomial 5, [83, 80, 9, 81, 48], ⟨68, true, (141733/1000000)⟩⟩, ⟨.polynomial 53, [88, 37, 14, 74, 42], ⟨38, true, (9867/100000)⟩⟩, ⟨.polynomial 7, [0, 66, 15, 67, 54], ⟨389, true, (6441/62500)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (6441/62500)⟩, ⟨38, true, (9867/100000)⟩, ⟨68, true, (141733/1000000)⟩, ⟨36, true, (75543/500000)⟩, ⟨28, true, (109207/1000000)⟩, ⟨468, true, (77957/250000)⟩, ⟨139, true, (43709/125000)⟩, ⟨129, true, (304069/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [9, 68, 76, 69, 47], ⟨138, true, (53187/500000)⟩⟩, ⟨.polynomial 9, [18, 63, 39, 71, 52], ⟨359, true, (113277/1000000)⟩⟩, ⟨.polynomial 10, [85, 64, 40, 65, 53], ⟨589, true, (27037/250000)⟩⟩, ⟨.polynomial 13, [4, 66, 86, 71, 53], ⟨358, true, (97901/1000000)⟩⟩, ⟨.polynomial 15, [20, 64, 84, 2, 46], ⟨59, true, (13643/125000)⟩⟩, ⟨.polynomial 16, [23, 65, 12, 67, 46], ⟨259, true, (121287/1000000)⟩⟩, ⟨.polynomial 17, [38, 96, 77, 23, 0, 9, 58], ⟨256, true, (5491/50000)⟩⟩, ⟨.polynomial 55, [31, 2, 7, 18, 71, 90, 61], ⟨789, true, (15291/125000)⟩⟩]
def state10 : List Endpoint := [⟨789, true, (15291/125000)⟩, ⟨256, true, (5491/50000)⟩, ⟨259, true, (121287/1000000)⟩, ⟨59, true, (13643/125000)⟩, ⟨358, true, (97901/1000000)⟩, ⟨589, true, (27037/250000)⟩, ⟨359, true, (113277/1000000)⟩, ⟨138, true, (53187/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [91, 72, 5, 29, 3, 32, 56], ⟨357, true, (54799/500000)⟩⟩, ⟨.polynomial 56, [46, 73, 90, 76, 94, 15, 61], ⟨147, true, (148293/1000000)⟩⟩, ⟨.polynomial 23, [89, 10, 69, 26, 12, 74, 40], ⟨78, true, (153761/1000000)⟩⟩, ⟨.polynomial 25, [28, 70, 7, 90, 12, 45, 60], ⟨367, true, (24691/250000)⟩⟩, ⟨.polynomial 33, [31, 86, 3], ⟨235, true, (83619/250000)⟩⟩, ⟨.polynomial 36, [1, 77, 38], ⟨369, true, (77233/250000)⟩⟩, ⟨.polynomial 57, [19, 41], ⟨489, true, (125447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [73, 90, 100, 37, 10, 9, 77], ⟨579, true, (24747/250000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (24747/250000)⟩, ⟨489, true, (125447/1000000)⟩, ⟨369, true, (77233/250000)⟩, ⟨235, true, (83619/250000)⟩, ⟨367, true, (24691/250000)⟩, ⟨78, true, (153761/1000000)⟩, ⟨147, true, (148293/1000000)⟩, ⟨357, true, (54799/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 9, 100, 104, 96, 23, 76], ⟨169, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 88, 95, 105, 28, 91, 1], ⟨567, true, (131597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 9, 29, 39, 98, 24, 78], ⟨179, true, (1157/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [72, 85, 101, 22, 14, 17, 79], ⟨569, true, (24533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [72, 6, 98, 23, 33, 90, 82], ⟨456, true, (39553/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [73, 85, 31, 42, 75, 16], ⟨57, false, (109703/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [74, 86, 32, 43, 105, 18, 19], ⟨578, true, (3327/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [74, 2, 107, 109, 75, 90, 21], ⟨369, false, (142227/250000)⟩⟩]
def state12 : List Endpoint := [⟨369, false, (142227/250000)⟩, ⟨578, true, (3327/20000)⟩, ⟨57, false, (109703/200000)⟩, ⟨456, true, (39553/200000)⟩, ⟨569, true, (24533/250000)⟩, ⟨179, true, (1157/6250)⟩, ⟨567, true, (131597/1000000)⟩, ⟨169, true, (15181/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [75, 3, 108, 110, 72, 9, 21], ⟨689, false, (304369/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 7, 104, 109, 42, 46], ⟨36, true, (151423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 3, 15, 37, 116, 13, 102], ⟨237, true, (135361/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [41, 52, 105, 106, 117, 0, 35], ⟨236, true, (2869/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [76, 20, 38, 17, 118, 104, 36], ⟨237, true, (34471/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [75, 20, 103, 0, 100, 15, 9], ⟨679, true, (120609/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [75, 96, 103, 2, 24, 28, 90], ⟨569, true, (99843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 21, 103, 106, 107, 99, 30], ⟨378, true, (94419/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (94419/1000000)⟩, ⟨569, true, (99843/1000000)⟩, ⟨679, true, (120609/1000000)⟩, ⟨237, true, (34471/250000)⟩, ⟨236, true, (2869/20000)⟩, ⟨237, true, (135361/1000000)⟩, ⟨36, true, (151423/1000000)⟩, ⟨689, false, (304369/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (94419/1000000)⟩, ⟨569, true, (99843/1000000)⟩, ⟨679, true, (120609/1000000)⟩, ⟨236, true, (2869/20000)⟩, ⟨36, true, (151423/1000000)⟩, ⟨689, false, (304369/500000)⟩, ⟨369, false, (142227/250000)⟩, ⟨578, true, (3327/20000)⟩, ⟨57, false, (109703/200000)⟩, ⟨456, true, (39553/200000)⟩, ⟨179, true, (1157/6250)⟩, ⟨567, true, (131597/1000000)⟩, ⟨169, true, (15181/125000)⟩, ⟨489, true, (125447/1000000)⟩, ⟨367, true, (24691/250000)⟩, ⟨78, true, (153761/1000000)⟩, ⟨789, true, (15291/125000)⟩, ⟨59, true, (13643/125000)⟩, ⟨389, true, (6441/62500)⟩, ⟨38, true, (9867/100000)⟩, ⟨28, true, (109207/1000000)⟩, ⟨468, true, (77957/250000)⟩, ⟨239, true, (348859/1000000)⟩, ⟨24, true, (62201/200000)⟩, ⟨35, true, (696503/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 21, 24, 27, 32, 33, 36, 37, 40, 47, 49, 50, 60, 61, 68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [6, 2, 51, 14, 55, 21, 13], ⟨478, true, (33601/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [28, 47, 0, 49, 24, 75, 21], ⟨27, true, (12851/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [28, 48, 9, 13, 26, 6, 21], ⟨37, true, (201227/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 19, 5, 49, 6, 66, 25], ⟨237, true, (71113/500000)⟩⟩, ⟨.polynomial 39, [69, 18], ⟨35, true, (349307/500000)⟩⟩, ⟨.polynomial 40, [70, 19], ⟨39, true, (349307/500000)⟩⟩, ⟨.polynomial 41, [4, 77, 68], ⟨24, true, (31451/100000)⟩⟩, ⟨.polynomial 42, [48, 4, 58], ⟨79, false, (545103/1000000)⟩⟩]
def state14 : List Endpoint := [⟨79, false, (545103/1000000)⟩, ⟨24, true, (31451/100000)⟩, ⟨39, true, (349307/500000)⟩, ⟨35, true, (349307/500000)⟩, ⟨237, true, (71113/500000)⟩, ⟨37, true, (201227/1000000)⟩, ⟨27, true, (12851/100000)⟩, ⟨478, true, (33601/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [80, 78, 17], ⟨45, true, (76753/200000)⟩⟩, ⟨.polynomial 44, [80, 24, 8], ⟨48, true, (76233/200000)⟩⟩, ⟨.polynomial 45, [80, 75, 21], ⟨57, true, (317597/1000000)⟩⟩, ⟨.polynomial 47, [14, 71, 64], ⟨123, true, (6589/20000)⟩⟩, ⟨.polynomial 48, [8, 40, 63], ⟨239, true, (359207/1000000)⟩⟩, ⟨.polynomial 49, [73, 71, 25], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 50, [66, 65, 24], ⟨139, true, (4639/12500)⟩⟩, ⟨.polynomial 51, [63, 14, 61], ⟨468, true, (80101/250000)⟩⟩]
def state15 : List Endpoint := [⟨468, true, (80101/250000)⟩, ⟨139, true, (4639/12500)⟩, ⟨129, true, (38431/125000)⟩, ⟨239, true, (359207/1000000)⟩, ⟨123, true, (6589/20000)⟩, ⟨57, true, (317597/1000000)⟩, ⟨48, true, (76233/200000)⟩, ⟨45, true, (76753/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 3, [92, 80, 89, 35, 57], ⟨28, true, (21939/200000)⟩⟩, ⟨.polynomial 58, [12, 82, 14, 87, 25], ⟨36, true, (76283/500000)⟩⟩, ⟨.polynomial 59, [0, 35, 12, 88, 60], ⟨69, true, (23281/250000)⟩⟩, ⟨.polynomial 52, [16, 0, 13, 84, 11], ⟨36, true, (153567/1000000)⟩⟩, ⟨.polynomial 5, [92, 89, 10, 90, 60], ⟨68, true, (144913/1000000)⟩⟩, ⟨.polynomial 53, [97, 39, 15, 84, 54], ⟨38, true, (24753/250000)⟩⟩, ⟨.polynomial 7, [0, 76, 16, 77, 65], ⟨389, true, (103379/1000000)⟩⟩, ⟨.polynomial 54, [11, 78, 86, 79, 59], ⟨138, true, (5403/50000)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (5403/50000)⟩, ⟨389, true, (103379/1000000)⟩, ⟨38, true, (24753/250000)⟩, ⟨68, true, (144913/1000000)⟩, ⟨36, true, (153567/1000000)⟩, ⟨69, true, (23281/250000)⟩, ⟨36, true, (76283/500000)⟩, ⟨28, true, (21939/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [19, 73, 41, 81, 64], ⟨359, true, (113697/1000000)⟩⟩, ⟨.polynomial 10, [94, 74, 42, 75, 65], ⟨589, true, (108249/1000000)⟩⟩, ⟨.polynomial 13, [4, 76, 95, 81, 65], ⟨358, true, (97943/1000000)⟩⟩, ⟨.polynomial 15, [21, 74, 93, 2, 58], ⟨59, true, (21897/200000)⟩⟩, ⟨.polynomial 16, [53, 75, 14, 77, 58], ⟨259, true, (121879/1000000)⟩⟩, ⟨.polynomial 22, [98, 80, 3, 26, 1, 29, 66], ⟨357, true, (55141/500000)⟩⟩, ⟨.polynomial 56, [59, 81, 97, 84, 101, 15, 71], ⟨147, true, (15067/100000)⟩⟩, ⟨.polynomial 23, [96, 8, 77, 25, 10, 82, 37], ⟨78, true, (154791/1000000)⟩⟩]
def state17 : List Endpoint := [⟨78, true, (154791/1000000)⟩, ⟨147, true, (15067/100000)⟩, ⟨357, true, (55141/500000)⟩, ⟨259, true, (121879/1000000)⟩, ⟨59, true, (21897/200000)⟩, ⟨358, true, (97943/1000000)⟩, ⟨589, true, (108249/1000000)⟩, ⟨359, true, (113697/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 25, [27, 78, 5, 97, 10, 43, 70], ⟨367, true, (12423/125000)⟩⟩, ⟨.polynomial 60, [98, 14, 35], ⟨79, true, (306733/1000000)⟩⟩, ⟨.polynomial 33, [30, 95, 4], ⟨235, true, (86377/250000)⟩⟩, ⟨.polynomial 61, [5, 2, 46], ⟨356, true, (341263/1000000)⟩⟩, ⟨.polynomial 36, [3, 87, 38], ⟨369, true, (312993/1000000)⟩⟩, ⟨.polynomial 57, [21, 42], ⟨489, true, (129747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [83, 100, 109, 36, 10, 9, 87], ⟨579, true, (49557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 97, 20, 113, 28, 100, 0], ⟨567, true, (13213/100000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (13213/100000)⟩, ⟨579, true, (49557/500000)⟩, ⟨489, true, (129747/1000000)⟩, ⟨369, true, (312993/1000000)⟩, ⟨356, true, (341263/1000000)⟩, ⟨235, true, (86377/250000)⟩, ⟨79, true, (306733/1000000)⟩, ⟨367, true, (12423/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨567, true, (13213/100000)⟩, ⟨489, true, (129747/1000000)⟩, ⟨369, true, (312993/1000000)⟩, ⟨356, true, (341263/1000000)⟩, ⟨235, true, (86377/250000)⟩, ⟨79, true, (306733/1000000)⟩, ⟨367, true, (12423/125000)⟩, ⟨78, true, (154791/1000000)⟩, ⟨147, true, (15067/100000)⟩, ⟨357, true, (55141/500000)⟩, ⟨259, true, (121879/1000000)⟩, ⟨59, true, (21897/200000)⟩, ⟨358, true, (97943/1000000)⟩, ⟨589, true, (108249/1000000)⟩, ⟨359, true, (113697/1000000)⟩, ⟨138, true, (5403/50000)⟩, ⟨389, true, (103379/1000000)⟩, ⟨38, true, (24753/250000)⟩, ⟨36, true, (153567/1000000)⟩, ⟨28, true, (21939/200000)⟩, ⟨468, true, (80101/250000)⟩, ⟨139, true, (4639/12500)⟩, ⟨239, true, (359207/1000000)⟩, ⟨57, true, (317597/1000000)⟩, ⟨45, true, (76753/200000)⟩, ⟨79, false, (545103/1000000)⟩, ⟨24, true, (31451/100000)⟩, ⟨39, true, (349307/500000)⟩, ⟨35, true, (349307/500000)⟩, ⟨237, true, (71113/500000)⟩, ⟨37, true, (201227/1000000)⟩, ⟨569, true, (99843/1000000)⟩, ⟨679, true, (120609/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 36, 37, 41, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [50, 3, 78, 18, 27, 11], ⟨69, true, (23327/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 4, 79, 19, 75, 22, 56], ⟨169, true, (122509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 11, 25, 32, 76, 23, 57], ⟨179, true, (12111/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [52, 5, 2, 21, 27, 68, 60], ⟨456, true, (10241/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [53, 63, 9, 34, 54, 15], ⟨57, false, (542991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 64, 10, 35, 82, 17, 18], ⟨578, true, (83229/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [54, 2, 84, 86, 55, 68, 20], ⟨369, false, (142213/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [55, 3, 85, 87, 52, 8, 20], ⟨689, false, (121629/200000)⟩⟩]
def state19 : List Endpoint := [⟨689, false, (121629/200000)⟩, ⟨369, false, (142213/250000)⟩, ⟨578, true, (83229/500000)⟩, ⟨57, false, (542991/1000000)⟩, ⟨456, true, (10241/50000)⟩, ⟨179, true, (12111/62500)⟩, ⟨169, true, (122509/1000000)⟩, ⟨69, true, (23327/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 8, 81, 86, 36, 38], ⟨36, true, (77059/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 9, 82, 87, 86, 16], ⟨68, true, (1163/8000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 42, 9, 83, 93, 39, 32], ⟨236, true, (146843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [54, 20, 80, 40, 77, 13, 42], ⟨679, true, (121463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 73, 80, 1, 22, 26, 67], ⟨569, true, (19997/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 21, 80, 83, 84, 76, 28], ⟨378, true, (94597/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [7, 2, 73, 20, 77, 34, 15], ⟨478, true, (136597/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [50, 69, 0, 71, 41, 96, 34], ⟨27, true, (32279/250000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (32279/250000)⟩, ⟨478, true, (136597/1000000)⟩, ⟨378, true, (94597/1000000)⟩, ⟨569, true, (19997/200000)⟩, ⟨679, true, (121463/1000000)⟩, ⟨236, true, (146843/1000000)⟩, ⟨68, true, (1163/8000)⟩, ⟨36, true, (77059/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 70, 10, 16, 44, 7, 33], ⟨37, true, (6327/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [51, 71, 11, 17, 21, 6, 88], ⟨237, true, (144691/1000000)⟩⟩, ⟨.polynomial 39, [91, 24], ⟨35, true, (349617/500000)⟩⟩, ⟨.polynomial 40, [92, 25], ⟨39, true, (349617/500000)⟩⟩, ⟨.polynomial 41, [4, 99, 90], ⟨24, true, (78779/250000)⟩⟩, ⟨.polynomial 62, [102, 20, 87], ⟨29, true, (69827/250000)⟩⟩, ⟨.polynomial 42, [71, 5, 81], ⟨79, false, (271933/500000)⟩⟩, ⟨.polynomial 43, [103, 101, 19], ⟨45, true, (19541/50000)⟩⟩]
def state21 : List Endpoint := [⟨45, true, (19541/50000)⟩, ⟨79, false, (271933/500000)⟩, ⟨29, true, (69827/250000)⟩, ⟨24, true, (78779/250000)⟩, ⟨39, true, (349617/500000)⟩, ⟨35, true, (349617/500000)⟩, ⟨237, true, (144691/1000000)⟩, ⟨37, true, (6327/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨45, true, (19541/50000)⟩, ⟨79, false, (271933/500000)⟩, ⟨29, true, (69827/250000)⟩, ⟨24, true, (78779/250000)⟩, ⟨39, true, (349617/500000)⟩, ⟨35, true, (349617/500000)⟩, ⟨237, true, (144691/1000000)⟩, ⟨37, true, (6327/31250)⟩, ⟨27, true, (32279/250000)⟩, ⟨478, true, (136597/1000000)⟩, ⟨378, true, (94597/1000000)⟩, ⟨569, true, (19997/200000)⟩, ⟨679, true, (121463/1000000)⟩, ⟨236, true, (146843/1000000)⟩, ⟨68, true, (1163/8000)⟩, ⟨689, false, (121629/200000)⟩, ⟨369, false, (142213/250000)⟩, ⟨57, false, (542991/1000000)⟩, ⟨179, true, (12111/62500)⟩, ⟨169, true, (122509/1000000)⟩, ⟨567, true, (13213/100000)⟩, ⟨59, true, (21897/200000)⟩, ⟨389, true, (103379/1000000)⟩, ⟨38, true, (24753/250000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 24, 35, 40, 41, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [69, 64, 20], ⟨57, true, (31813/100000)⟩⟩, ⟨.polynomial 47, [14, 60, 53], ⟨123, true, (332843/1000000)⟩⟩, ⟨.polynomial 48, [8, 29, 52], ⟨239, true, (45209/125000)⟩⟩, ⟨.polynomial 49, [62, 60, 22], ⟨129, true, (308509/1000000)⟩⟩, ⟨.polynomial 50, [55, 54, 22], ⟨139, true, (5934/15625)⟩⟩, ⟨.polynomial 51, [52, 14, 50], ⟨468, true, (322597/1000000)⟩⟩, ⟨.polynomial 3, [80, 69, 8, 29, 46], ⟨28, true, (21969/200000)⟩⟩, ⟨.polynomial 58, [12, 71, 14, 76, 24], ⟨36, true, (154437/1000000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (154437/1000000)⟩, ⟨28, true, (21969/200000)⟩, ⟨468, true, (322597/1000000)⟩, ⟨139, true, (5934/15625)⟩, ⟨129, true, (308509/1000000)⟩, ⟨239, true, (45209/125000)⟩, ⟨123, true, (332843/1000000)⟩, ⟨57, true, (31813/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [0, 29, 12, 77, 49], ⟨69, true, (93483/1000000)⟩⟩, ⟨.polynomial 53, [83, 31, 13, 71, 41], ⟨38, true, (99129/1000000)⟩⟩, ⟨.polynomial 7, [0, 63, 14, 64, 52], ⟨389, true, (51739/500000)⟩⟩, ⟨.polynomial 54, [9, 65, 73, 66, 46], ⟨138, true, (54269/500000)⟩⟩, ⟨.polynomial 9, [17, 60, 33, 68, 51], ⟨359, true, (113841/1000000)⟩⟩, ⟨.polynomial 10, [81, 61, 34, 62, 52], ⟨589, true, (21659/200000)⟩⟩, ⟨.polynomial 13, [4, 63, 82, 68, 52], ⟨358, true, (97957/1000000)⟩⟩, ⟨.polynomial 15, [19, 61, 80, 2, 45], ⟨59, true, (27397/250000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (27397/250000)⟩, ⟨358, true, (97957/1000000)⟩, ⟨589, true, (21659/200000)⟩, ⟨359, true, (113841/1000000)⟩, ⟨138, true, (54269/500000)⟩, ⟨389, true, (51739/500000)⟩, ⟨38, true, (99129/1000000)⟩, ⟨69, true, (93483/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 16, [40, 62, 12, 64, 45], ⟨259, true, (24413/200000)⟩⟩, ⟨.polynomial 22, [85, 67, 3, 24, 1, 27, 53], ⟨357, true, (110479/1000000)⟩⟩, ⟨.polynomial 56, [46, 68, 84, 71, 88, 13, 58], ⟨147, true, (151629/1000000)⟩⟩, ⟨.polynomial 23, [83, 8, 64, 23, 33, 69, 35], ⟨78, true, (31/200)⟩⟩, ⟨.polynomial 25, [25, 65, 5, 84, 10, 40, 57], ⟨367, true, (99529/1000000)⟩⟩, ⟨.polynomial 60, [85, 12, 33], ⟨79, true, (153973/500000)⟩⟩, ⟨.polynomial 33, [28, 82, 4], ⟨235, true, (34817/100000)⟩⟩, ⟨.polynomial 61, [5, 2, 43], ⟨356, true, (171069/500000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (171069/500000)⟩, ⟨235, true, (34817/100000)⟩, ⟨79, true, (153973/500000)⟩, ⟨367, true, (99529/1000000)⟩, ⟨78, true, (31/200)⟩, ⟨147, true, (151629/1000000)⟩, ⟨357, true, (110479/1000000)⟩, ⟨259, true, (24413/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [3, 74, 36], ⟨369, true, (39249/125000)⟩⟩, ⟨.polynomial 57, [19, 40], ⟨489, true, (65411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [70, 87, 96, 34, 10, 9, 74], ⟨579, true, (99153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 84, 18, 99, 26, 87, 0], ⟨567, true, (132227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [69, 4, 97, 20, 32, 12], ⟨69, true, (93501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 5, 98, 21, 94, 24, 75], ⟨169, true, (30857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 12, 29, 37, 95, 25, 76], ⟨179, true, (197087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [71, 6, 2, 23, 31, 87, 79], ⟨456, true, (51953/250000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (51953/250000)⟩, ⟨179, true, (197087/1000000)⟩, ⟨169, true, (30857/250000)⟩, ⟨69, true, (93501/1000000)⟩, ⟨567, true, (132227/1000000)⟩, ⟨579, true, (99153/1000000)⟩, ⟨489, true, (65411/500000)⟩, ⟨369, true, (39249/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [72, 82, 10, 39, 73, 16], ⟨57, false, (541513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 83, 11, 40, 101, 18, 19], ⟨578, true, (166493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [73, 2, 103, 105, 74, 87, 21], ⟨369, false, (8888/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [74, 3, 104, 106, 71, 9, 21], ⟨689, false, (607993/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 8, 100, 105, 41, 43], ⟨36, true, (77429/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 9, 101, 106, 105, 17], ⟨68, true, (9113/62500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [39, 50, 9, 102, 112, 44, 35], ⟨236, true, (147829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [73, 21, 99, 45, 96, 14, 50], ⟨679, true, (30409/250000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (30409/250000)⟩, ⟨236, true, (147829/1000000)⟩, ⟨68, true, (9113/62500)⟩, ⟨36, true, (77429/500000)⟩, ⟨689, false, (607993/1000000)⟩, ⟨369, false, (8888/15625)⟩, ⟨578, true, (166493/1000000)⟩, ⟨57, false, (541513/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨679, true, (30409/250000)⟩, ⟨236, true, (147829/1000000)⟩, ⟨68, true, (9113/62500)⟩, ⟨36, true, (77429/500000)⟩, ⟨689, false, (607993/1000000)⟩, ⟨369, false, (8888/15625)⟩, ⟨578, true, (166493/1000000)⟩, ⟨57, false, (541513/1000000)⟩, ⟨456, true, (51953/250000)⟩, ⟨179, true, (197087/1000000)⟩, ⟨169, true, (30857/250000)⟩, ⟨69, true, (93501/1000000)⟩, ⟨567, true, (132227/1000000)⟩, ⟨489, true, (65411/500000)⟩, ⟨235, true, (34817/100000)⟩, ⟨367, true, (99529/1000000)⟩, ⟨147, true, (151629/1000000)⟩, ⟨259, true, (24413/200000)⟩, ⟨59, true, (27397/250000)⟩, ⟨359, true, (113841/1000000)⟩, ⟨138, true, (54269/500000)⟩, ⟨389, true, (51739/500000)⟩, ⟨38, true, (99129/1000000)⟩, ⟨28, true, (21969/200000)⟩, ⟨468, true, (322597/1000000)⟩, ⟨24, true, (78779/250000)⟩, ⟨35, true, (349617/500000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 21, 23, 24, 27, 28, 29, 30, 33, 34, 43, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [36, 55, 62, 1, 17, 19, 49], ⟨569, true, (1563/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [35, 17, 62, 65, 66, 58, 21], ⟨378, true, (11831/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [7, 2, 55, 17, 59, 26, 15], ⟨478, true, (27431/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [32, 51, 0, 53, 28, 78, 26], ⟨27, true, (12923/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 52, 10, 16, 30, 7, 26], ⟨37, true, (25353/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [33, 53, 11, 17, 19, 6, 70], ⟨237, true, (2907/20000)⟩⟩, ⟨.polynomial 39, [73, 21], ⟨35, true, (699379/1000000)⟩⟩, ⟨.polynomial 40, [74, 22], ⟨39, true, (699379/1000000)⟩⟩]
def state27 : List Endpoint := [⟨39, true, (699379/1000000)⟩, ⟨35, true, (699379/1000000)⟩, ⟨237, true, (2907/20000)⟩, ⟨37, true, (25353/125000)⟩, ⟨27, true, (12923/100000)⟩, ⟨478, true, (27431/200000)⟩, ⟨378, true, (11831/125000)⟩, ⟨569, true, (1563/15625)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [4, 81, 72], ⟨24, true, (31523/100000)⟩⟩, ⟨.polynomial 62, [84, 20, 69], ⟨29, true, (279501/1000000)⟩⟩, ⟨.polynomial 42, [53, 5, 63], ⟨79, false, (271753/500000)⟩⟩, ⟨.polynomial 43, [85, 83, 19], ⟨45, true, (98453/250000)⟩⟩, ⟨.polynomial 45, [84, 79, 24], ⟨57, true, (318227/1000000)⟩⟩, ⟨.polynomial 47, [14, 75, 68], ⟨123, true, (333829/1000000)⟩⟩, ⟨.polynomial 48, [8, 44, 67], ⟨239, true, (362331/1000000)⟩⟩, ⟨.polynomial 49, [77, 75, 25], ⟨129, true, (77357/250000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (77357/250000)⟩, ⟨239, true, (362331/1000000)⟩, ⟨123, true, (333829/1000000)⟩, ⟨57, true, (318227/1000000)⟩, ⟨45, true, (98453/250000)⟩, ⟨79, false, (271753/500000)⟩, ⟨29, true, (279501/1000000)⟩, ⟨24, true, (31523/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [70, 69, 25], ⟨139, true, (383087/1000000)⟩⟩, ⟨.polynomial 51, [67, 14, 65], ⟨468, true, (64631/200000)⟩⟩, ⟨.polynomial 3, [95, 84, 8, 40, 61], ⟨28, true, (109907/1000000)⟩⟩, ⟨.polynomial 58, [12, 86, 14, 91, 26], ⟨36, true, (30989/200000)⟩⟩, ⟨.polynomial 59, [0, 38, 12, 92, 64], ⟨69, true, (4679/50000)⟩⟩, ⟨.polynomial 53, [98, 42, 13, 86, 56], ⟨38, true, (99159/1000000)⟩⟩, ⟨.polynomial 7, [0, 78, 14, 79, 67], ⟨389, true, (51751/500000)⟩⟩, ⟨.polynomial 54, [9, 80, 88, 81, 61], ⟨138, true, (108677/1000000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (108677/1000000)⟩, ⟨389, true, (51751/500000)⟩, ⟨38, true, (99159/1000000)⟩, ⟨69, true, (4679/50000)⟩, ⟨36, true, (30989/200000)⟩, ⟨28, true, (109907/1000000)⟩, ⟨468, true, (64631/200000)⟩, ⟨139, true, (383087/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [17, 75, 42, 83, 66], ⟨359, true, (113879/1000000)⟩⟩, ⟨.polynomial 10, [96, 76, 43, 77, 67], ⟨589, true, (108309/1000000)⟩⟩, ⟨.polynomial 13, [4, 78, 97, 83, 67], ⟨358, true, (97961/1000000)⟩⟩, ⟨.polynomial 15, [19, 76, 95, 2, 60], ⟨59, true, (109613/1000000)⟩⟩, ⟨.polynomial 16, [55, 77, 12, 79, 60], ⟨259, true, (61113/500000)⟩⟩, ⟨.polynomial 22, [100, 82, 3, 24, 1, 27, 68], ⟨357, true, (13817/125000)⟩⟩, ⟨.polynomial 56, [61, 83, 99, 86, 103, 13, 73], ⟨147, true, (37999/250000)⟩⟩, ⟨.polynomial 23, [98, 8, 79, 23, 33, 84, 36], ⟨78, true, (155103/1000000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (155103/1000000)⟩, ⟨147, true, (37999/250000)⟩, ⟨357, true, (13817/125000)⟩, ⟨259, true, (61113/500000)⟩, ⟨59, true, (109613/1000000)⟩, ⟨358, true, (97961/1000000)⟩, ⟨589, true, (108309/1000000)⟩, ⟨359, true, (113879/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 25, [25, 80, 5, 99, 10, 44, 72], ⟨367, true, (2489/25000)⟩⟩, ⟨.polynomial 60, [100, 12, 33], ⟨79, true, (38527/125000)⟩⟩, ⟨.polynomial 33, [28, 97, 4], ⟨235, true, (174443/500000)⟩⟩, ⟨.polynomial 61, [5, 2, 47], ⟨356, true, (342323/1000000)⟩⟩, ⟨.polynomial 36, [3, 89, 36], ⟨369, true, (78549/250000)⟩⟩, ⟨.polynomial 57, [19, 41], ⟨489, true, (16387/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [85, 102, 111, 34, 10, 9, 89], ⟨579, true, (49589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [85, 99, 18, 114, 26, 102, 0], ⟨567, true, (16531/125000)⟩⟩]
def state31 : List Endpoint := [⟨567, true, (16531/125000)⟩, ⟨579, true, (49589/500000)⟩, ⟨489, true, (16387/125000)⟩, ⟨369, true, (78549/250000)⟩, ⟨356, true, (342323/1000000)⟩, ⟨235, true, (174443/500000)⟩, ⟨79, true, (38527/125000)⟩, ⟨367, true, (2489/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨567, true, (16531/125000)⟩, ⟨489, true, (16387/125000)⟩, ⟨369, true, (78549/250000)⟩, ⟨356, true, (342323/1000000)⟩, ⟨235, true, (174443/500000)⟩, ⟨79, true, (38527/125000)⟩, ⟨367, true, (2489/25000)⟩, ⟨78, true, (155103/1000000)⟩, ⟨147, true, (37999/250000)⟩, ⟨357, true, (13817/125000)⟩, ⟨259, true, (61113/500000)⟩, ⟨59, true, (109613/1000000)⟩, ⟨358, true, (97961/1000000)⟩, ⟨589, true, (108309/1000000)⟩, ⟨359, true, (113879/1000000)⟩, ⟨138, true, (108677/1000000)⟩, ⟨389, true, (51751/500000)⟩, ⟨38, true, (99159/1000000)⟩, ⟨36, true, (30989/200000)⟩, ⟨28, true, (109907/1000000)⟩, ⟨468, true, (64631/200000)⟩, ⟨139, true, (383087/1000000)⟩, ⟨239, true, (362331/1000000)⟩, ⟨57, true, (318227/1000000)⟩, ⟨45, true, (98453/250000)⟩, ⟨79, false, (271753/500000)⟩, ⟨24, true, (31523/100000)⟩, ⟨39, true, (699379/1000000)⟩, ⟨35, true, (699379/1000000)⟩, ⟨237, true, (2907/20000)⟩, ⟨37, true, (25353/125000)⟩, ⟨569, true, (1563/15625)⟩, ⟨679, true, (30409/250000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 31, 32, 33, 34, 35, 39, 40, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [50, 3, 78, 18, 27, 11], ⟨69, true, (5849/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 4, 79, 19, 75, 22, 56], ⟨169, true, (123779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 11, 25, 32, 76, 23, 57], ⟨179, true, (198321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [52, 5, 2, 21, 27, 68, 60], ⟨456, true, (209007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [53, 63, 9, 34, 54, 15], ⟨57, false, (135271/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 64, 10, 35, 82, 17, 18], ⟨578, true, (20813/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [54, 2, 84, 86, 55, 68, 20], ⟨369, false, (568827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [55, 3, 85, 87, 52, 8, 20], ⟨689, false, (121591/200000)⟩⟩]
def state32 : List Endpoint := [⟨689, false, (121591/200000)⟩, ⟨369, false, (568827/1000000)⟩, ⟨578, true, (20813/125000)⟩, ⟨57, false, (135271/250000)⟩, ⟨456, true, (209007/1000000)⟩, ⟨179, true, (198321/1000000)⟩, ⟨169, true, (123779/1000000)⟩, ⟨69, true, (5849/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 8, 81, 86, 36, 38], ⟨36, true, (38767/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 9, 82, 87, 86, 16], ⟨68, true, (145941/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 42, 9, 83, 93, 39, 32], ⟨236, true, (148099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [54, 20, 80, 40, 77, 13, 42], ⟨679, true, (30419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 73, 80, 1, 22, 26, 67], ⟨569, true, (5003/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 21, 80, 83, 84, 76, 28], ⟨378, true, (94663/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [7, 2, 73, 20, 77, 34, 15], ⟨478, true, (8581/62500)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [50, 69, 0, 71, 41, 96, 34], ⟨27, true, (129257/1000000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (129257/1000000)⟩, ⟨478, true, (8581/62500)⟩, ⟨378, true, (94663/1000000)⟩, ⟨569, true, (5003/50000)⟩, ⟨679, true, (30419/250000)⟩, ⟨236, true, (148099/1000000)⟩, ⟨68, true, (145941/1000000)⟩, ⟨36, true, (38767/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 70, 10, 16, 44, 7, 33], ⟨37, true, (5073/25000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [51, 71, 11, 17, 21, 6, 88], ⟨237, true, (18191/125000)⟩⟩, ⟨.polynomial 39, [91, 24], ⟨35, true, (69941/100000)⟩⟩, ⟨.polynomial 40, [92, 25], ⟨39, true, (69941/100000)⟩⟩, ⟨.polynomial 41, [4, 99, 90], ⟨24, true, (315257/1000000)⟩⟩, ⟨.polynomial 62, [102, 20, 87], ⟨29, true, (8737/31250)⟩⟩, ⟨.polynomial 42, [71, 5, 81], ⟨79, false, (54341/100000)⟩⟩, ⟨.polynomial 43, [103, 101, 19], ⟨45, true, (395007/1000000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (395007/1000000)⟩, ⟨79, false, (54341/100000)⟩, ⟨29, true, (8737/31250)⟩, ⟨24, true, (315257/1000000)⟩, ⟨39, true, (69941/100000)⟩, ⟨35, true, (69941/100000)⟩, ⟨237, true, (18191/125000)⟩, ⟨37, true, (5073/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (395007/1000000)⟩, ⟨79, false, (54341/100000)⟩, ⟨29, true, (8737/31250)⟩, ⟨24, true, (315257/1000000)⟩, ⟨39, true, (69941/100000)⟩, ⟨35, true, (69941/100000)⟩, ⟨237, true, (18191/125000)⟩, ⟨37, true, (5073/25000)⟩, ⟨27, true, (129257/1000000)⟩, ⟨478, true, (8581/62500)⟩, ⟨378, true, (94663/1000000)⟩, ⟨569, true, (5003/50000)⟩, ⟨679, true, (30419/250000)⟩, ⟨236, true, (148099/1000000)⟩, ⟨68, true, (145941/1000000)⟩, ⟨689, false, (121591/200000)⟩, ⟨369, false, (568827/1000000)⟩, ⟨57, false, (135271/250000)⟩, ⟨179, true, (198321/1000000)⟩, ⟨169, true, (123779/1000000)⟩, ⟨567, true, (16531/125000)⟩, ⟨59, true, (109613/1000000)⟩, ⟨389, true, (51751/500000)⟩, ⟨38, true, (99159/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 24, 35, 40, 41, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [69, 64, 20], ⟨57, true, (39781/125000)⟩⟩, ⟨.polynomial 47, [14, 60, 53], ⟨123, true, (334099/1000000)⟩⟩, ⟨.polynomial 48, [8, 29, 52], ⟨239, true, (362509/1000000)⟩⟩, ⟨.polynomial 49, [62, 60, 22], ⟨129, true, (309779/1000000)⟩⟩, ⟨.polynomial 50, [55, 54, 22], ⟨139, true, (384321/1000000)⟩⟩, ⟨.polynomial 51, [52, 14, 50], ⟨468, true, (10103/31250)⟩⟩, ⟨.polynomial 3, [80, 69, 8, 29, 46], ⟨28, true, (109927/1000000)⟩⟩, ⟨.polynomial 58, [12, 71, 14, 76, 24], ⟨36, true, (155089/1000000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (155089/1000000)⟩, ⟨28, true, (109927/1000000)⟩, ⟨468, true, (10103/31250)⟩, ⟨139, true, (384321/1000000)⟩, ⟨129, true, (309779/1000000)⟩, ⟨239, true, (362509/1000000)⟩, ⟨123, true, (334099/1000000)⟩, ⟨57, true, (39781/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 59, [0, 29, 12, 77, 49], ⟨69, true, (18721/200000)⟩⟩, ⟨.polynomial 53, [83, 31, 13, 71, 41], ⟨38, true, (49583/500000)⟩⟩, ⟨.polynomial 7, [0, 63, 14, 64, 52], ⟨389, true, (25877/250000)⟩⟩, ⟨.polynomial 54, [9, 65, 73, 66, 46], ⟨138, true, (21743/200000)⟩⟩, ⟨.polynomial 9, [17, 60, 33, 68, 51], ⟨359, true, (3559/31250)⟩⟩, ⟨.polynomial 10, [81, 61, 34, 62, 52], ⟨589, true, (108313/1000000)⟩⟩, ⟨.polynomial 13, [4, 63, 82, 68, 52], ⟨358, true, (48981/500000)⟩⟩, ⟨.polynomial 15, [19, 61, 80, 2, 45], ⟨59, true, (54809/500000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (54809/500000)⟩, ⟨358, true, (48981/500000)⟩, ⟨589, true, (108313/1000000)⟩, ⟨359, true, (3559/31250)⟩, ⟨138, true, (21743/200000)⟩, ⟨389, true, (25877/250000)⟩, ⟨38, true, (49583/500000)⟩, ⟨69, true, (18721/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 16, [40, 62, 12, 64, 45], ⟨259, true, (122287/1000000)⟩⟩, ⟨.polynomial 22, [85, 67, 3, 24, 1, 27, 53], ⟨357, true, (110551/1000000)⟩⟩, ⟨.polynomial 56, [46, 68, 84, 71, 88, 13, 58], ⟨147, true, (152133/1000000)⟩⟩, ⟨.polynomial 23, [83, 8, 64, 23, 33, 69, 35], ⟨78, true, (155133/1000000)⟩⟩, ⟨.polynomial 25, [25, 65, 5, 84, 10, 40, 57], ⟨367, true, (99567/1000000)⟩⟩, ⟨.polynomial 60, [85, 12, 33], ⟨79, true, (308281/1000000)⟩⟩, ⟨.polynomial 33, [28, 82, 4], ⟨235, true, (349079/1000000)⟩⟩, ⟨.polynomial 61, [5, 2, 43], ⟨356, true, (171183/500000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (171183/500000)⟩, ⟨235, true, (349079/1000000)⟩, ⟨79, true, (308281/1000000)⟩, ⟨367, true, (99567/1000000)⟩, ⟨78, true, (155133/1000000)⟩, ⟨147, true, (152133/1000000)⟩, ⟨357, true, (110551/1000000)⟩, ⟨259, true, (122287/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [3, 74, 36], ⟨369, true, (314243/1000000)⟩⟩, ⟨.polynomial 57, [19, 40], ⟨489, true, (26233/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [70, 87, 96, 34, 10, 9, 74], ⟨579, true, (99187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 84, 18, 99, 26, 87, 0], ⟨567, true, (132253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [69, 4, 97, 20, 32, 12], ⟨69, true, (46803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 5, 98, 21, 94, 24, 75], ⟨169, true, (12391/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 12, 29, 37, 95, 25, 76], ⟨179, true, (24847/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [71, 6, 2, 23, 31, 87, 79], ⟨456, true, (3273/15625)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (3273/15625)⟩, ⟨179, true, (24847/125000)⟩, ⟨169, true, (12391/100000)⟩, ⟨69, true, (46803/500000)⟩, ⟨567, true, (132253/1000000)⟩, ⟨579, true, (99187/1000000)⟩, ⟨489, true, (26233/200000)⟩, ⟨369, true, (314243/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [72, 82, 10, 39, 73, 16], ⟨57, false, (54097/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 83, 11, 40, 101, 18, 19], ⟨578, true, (166507/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [73, 2, 103, 105, 74, 87, 21], ⟨369, false, (284413/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [74, 3, 104, 106, 71, 9, 21], ⟨689, false, (121589/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 8, 100, 105, 41, 43], ⟨36, true, (77561/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 9, 101, 106, 105, 17], ⟨68, true, (145977/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [39, 50, 9, 102, 112, 44, 35], ⟨236, true, (37043/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [73, 21, 99, 45, 96, 14, 50], ⟨679, true, (121689/1000000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (121689/1000000)⟩, ⟨236, true, (37043/250000)⟩, ⟨68, true, (145977/1000000)⟩, ⟨36, true, (77561/500000)⟩, ⟨689, false, (121589/200000)⟩, ⟨369, false, (284413/500000)⟩, ⟨578, true, (166507/1000000)⟩, ⟨57, false, (54097/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨679, true, (121689/1000000)⟩, ⟨236, true, (37043/250000)⟩, ⟨68, true, (145977/1000000)⟩, ⟨36, true, (77561/500000)⟩, ⟨689, false, (121589/200000)⟩, ⟨369, false, (284413/500000)⟩, ⟨578, true, (166507/1000000)⟩, ⟨57, false, (54097/100000)⟩, ⟨456, true, (3273/15625)⟩, ⟨179, true, (24847/125000)⟩, ⟨169, true, (12391/100000)⟩, ⟨69, true, (46803/500000)⟩, ⟨567, true, (132253/1000000)⟩, ⟨489, true, (26233/200000)⟩, ⟨235, true, (349079/1000000)⟩, ⟨367, true, (99567/1000000)⟩, ⟨147, true, (152133/1000000)⟩, ⟨259, true, (122287/1000000)⟩, ⟨59, true, (54809/500000)⟩, ⟨358, true, (48981/500000)⟩, ⟨589, true, (108313/1000000)⟩, ⟨359, true, (3559/31250)⟩, ⟨138, true, (21743/200000)⟩, ⟨389, true, (25877/250000)⟩, ⟨38, true, (49583/500000)⟩, ⟨28, true, (109927/1000000)⟩, ⟨468, true, (10103/31250)⟩, ⟨24, true, (315257/1000000)⟩, ⟨35, true, (69941/100000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 43, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [38, 55, 62, 1, 17, 21, 50], ⟨569, true, (10007/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [37, 17, 62, 65, 66, 58, 23], ⟨378, true, (94667/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [7, 2, 55, 17, 59, 28, 15], ⟨478, true, (34333/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [34, 52, 0, 54, 30, 78, 28], ⟨27, true, (8079/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [34, 53, 10, 16, 32, 7, 28], ⟨37, true, (202943/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [35, 54, 11, 17, 19, 6, 70], ⟨237, true, (18197/125000)⟩⟩, ⟨.polynomial 39, [73, 21], ⟨35, true, (699417/1000000)⟩⟩, ⟨.polynomial 40, [74, 22], ⟨39, true, (699417/1000000)⟩⟩]
def state40 : List Endpoint := [⟨39, true, (699417/1000000)⟩, ⟨35, true, (699417/1000000)⟩, ⟨237, true, (18197/125000)⟩, ⟨37, true, (202943/1000000)⟩, ⟨27, true, (8079/62500)⟩, ⟨478, true, (34333/250000)⟩, ⟨378, true, (94667/1000000)⟩, ⟨569, true, (10007/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [4, 81, 72], ⟨24, true, (4926/15625)⟩⟩, ⟨.polynomial 62, [84, 20, 69], ⟨29, true, (139803/500000)⟩⟩, ⟨.polynomial 42, [54, 5, 63], ⟨79, false, (543387/1000000)⟩⟩, ⟨.polynomial 43, [85, 83, 19], ⟨45, true, (24717/62500)⟩⟩, ⟨.polynomial 45, [84, 79, 24], ⟨57, true, (318253/1000000)⟩⟩, ⟨.polynomial 47, [14, 75, 68], ⟨123, true, (83543/250000)⟩⟩, ⟨.polynomial 48, [8, 46, 67], ⟨239, true, (362557/1000000)⟩⟩, ⟨.polynomial 49, [77, 75, 25], ⟨129, true, (30991/100000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (30991/100000)⟩, ⟨239, true, (362557/1000000)⟩, ⟨123, true, (83543/250000)⟩, ⟨57, true, (318253/1000000)⟩, ⟨45, true, (24717/62500)⟩, ⟨79, false, (543387/1000000)⟩, ⟨29, true, (139803/500000)⟩, ⟨24, true, (4926/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 50, [70, 69, 25], ⟨139, true, (48097/125000)⟩⟩, ⟨.polynomial 51, [68, 14, 66], ⟨468, true, (80833/250000)⟩⟩, ⟨.polynomial 3, [95, 84, 8, 42, 62], ⟨28, true, (27483/250000)⟩⟩, ⟨.polynomial 58, [12, 86, 14, 91, 26], ⟨36, true, (155127/1000000)⟩⟩, ⟨.polynomial 59, [0, 38, 12, 92, 65], ⟨69, true, (23403/250000)⟩⟩, ⟨.polynomial 53, [98, 44, 13, 86, 58], ⟨38, true, (99167/1000000)⟩⟩, ⟨.polynomial 7, [0, 78, 14, 79, 68], ⟨389, true, (103509/1000000)⟩⟩, ⟨.polynomial 54, [9, 80, 88, 81, 63], ⟨138, true, (4349/40000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (4349/40000)⟩, ⟨389, true, (103509/1000000)⟩, ⟨38, true, (99167/1000000)⟩, ⟨69, true, (23403/250000)⟩, ⟨36, true, (155127/1000000)⟩, ⟨28, true, (27483/250000)⟩, ⟨468, true, (80833/250000)⟩, ⟨139, true, (48097/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 9, [17, 76, 42, 83, 67], ⟨359, true, (11389/100000)⟩⟩, ⟨.polynomial 15, [17, 75, 93, 0, 60], ⟨59, true, (109619/1000000)⟩⟩, ⟨.polynomial 16, [55, 76, 10, 78, 60], ⟨259, true, (12231/100000)⟩⟩, ⟨.polynomial 22, [98, 80, 47, 22, 1, 25, 68], ⟨357, true, (55277/500000)⟩⟩, ⟨.polynomial 56, [61, 81, 97, 84, 101, 11, 72], ⟨147, true, (152183/1000000)⟩⟩, ⟨.polynomial 23, [96, 6, 78, 21, 31, 82, 34], ⟨78, true, (7757/50000)⟩⟩, ⟨.polynomial 25, [23, 79, 49, 97, 8, 42, 72], ⟨367, true, (6223/62500)⟩⟩, ⟨.polynomial 60, [98, 10, 31], ⟨79, true, (308301/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (308301/1000000)⟩, ⟨367, true, (6223/62500)⟩, ⟨78, true, (7757/50000)⟩, ⟨147, true, (152183/1000000)⟩, ⟨357, true, (55277/500000)⟩, ⟨259, true, (12231/100000)⟩, ⟨59, true, (109619/1000000)⟩, ⟨359, true, (11389/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨79, true, (308301/1000000)⟩, ⟨367, true, (6223/62500)⟩, ⟨78, true, (7757/50000)⟩, ⟨147, true, (152183/1000000)⟩, ⟨357, true, (55277/500000)⟩, ⟨259, true, (12231/100000)⟩, ⟨59, true, (109619/1000000)⟩, ⟨359, true, (11389/100000)⟩, ⟨138, true, (4349/40000)⟩, ⟨389, true, (103509/1000000)⟩, ⟨38, true, (99167/1000000)⟩, ⟨69, true, (23403/250000)⟩, ⟨36, true, (155127/1000000)⟩, ⟨28, true, (27483/250000)⟩, ⟨468, true, (80833/250000)⟩, ⟨139, true, (48097/125000)⟩, ⟨239, true, (362557/1000000)⟩, ⟨57, true, (318253/1000000)⟩, ⟨45, true, (24717/62500)⟩, ⟨79, false, (543387/1000000)⟩, ⟨24, true, (4926/15625)⟩, ⟨35, true, (699417/1000000)⟩, ⟨237, true, (18197/125000)⟩, ⟨37, true, (202943/1000000)⟩, ⟨27, true, (8079/62500)⟩, ⟨569, true, (10007/100000)⟩, ⟨679, true, (121689/1000000)⟩, ⟨689, false, (121589/200000)⟩, ⟨369, false, (284413/500000)⟩, ⟨578, true, (166507/1000000)⟩, ⟨567, true, (132253/1000000)⟩, ⟨358, true, (48981/500000)⟩, ⟨589, true, (108313/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨468, false, (122677/200000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 25, 26, 27, 28, 31, 32, 36, 37, 38, 44, 51, 52, 61, 62, 63, 64, 65, 66, 68, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [22, 62, 4], ⟨235, true, (34913/100000)⟩⟩, ⟨.polynomial 61, [5, 2, 31], ⟨356, true, (2739/8000)⟩⟩, ⟨.polynomial 36, [3, 55, 28], ⟨369, true, (314257/1000000)⟩⟩, ⟨.polynomial 57, [17, 30], ⟨489, true, (131183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [52, 67, 76, 28, 10, 9, 56], ⟨579, true, (9919/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [52, 64, 16, 79, 22, 67, 0], ⟨567, true, (66127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 4, 77, 18, 73, 21, 56], ⟨169, true, (61979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 11, 24, 30, 74, 22, 57], ⟨179, true, (198943/1000000)⟩⟩]
def state44 : List Endpoint := [⟨179, true, (198943/1000000)⟩, ⟨169, true, (61979/500000)⟩, ⟨567, true, (66127/500000)⟩, ⟨579, true, (9919/100000)⟩, ⟨489, true, (131183/1000000)⟩, ⟨369, true, (314257/1000000)⟩, ⟨356, true, (2739/8000)⟩, ⟨235, true, (34913/100000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [53, 5, 19, 20, 26, 66, 60], ⟨456, true, (52413/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [54, 62, 9, 32, 55, 15], ⟨57, false, (540943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [54, 1, 81, 83, 52, 6, 42], ⟨689, false, (303971/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [1, 5, 77, 82, 32, 34], ⟨36, true, (31027/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [2, 6, 78, 83, 82, 14], ⟨68, true, (29197/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [32, 39, 24, 79, 89, 35, 29], ⟨236, true, (148191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [55, 18, 76, 36, 73, 11, 39], ⟨679, true, (121693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [55, 70, 76, 1, 20, 22, 65], ⟨569, true, (100073/1000000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (100073/1000000)⟩, ⟨679, true, (121693/1000000)⟩, ⟨236, true, (148191/1000000)⟩, ⟨68, true, (29197/200000)⟩, ⟨36, true, (31027/200000)⟩, ⟨689, false, (303971/500000)⟩, ⟨57, false, (540943/1000000)⟩, ⟨456, true, (52413/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 19, 76, 79, 80, 73, 24], ⟨378, true, (23667/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [45, 2, 70, 18, 74, 31, 13], ⟨478, true, (137341/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [53, 67, 0, 69, 38, 92, 31], ⟨27, true, (64633/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 68, 48, 13, 40, 7, 29], ⟨37, true, (50737/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [54, 69, 49, 14, 19, 6, 84], ⟨237, true, (145589/1000000)⟩⟩, ⟨.polynomial 39, [87, 22], ⟨35, true, (349709/500000)⟩⟩, ⟨.polynomial 40, [88, 23], ⟨39, true, (349709/500000)⟩⟩, ⟨.polynomial 42, [68, 3, 76], ⟨79, false, (271691/500000)⟩⟩]
def state46 : List Endpoint := [⟨79, false, (271691/500000)⟩, ⟨39, true, (349709/500000)⟩, ⟨35, true, (349709/500000)⟩, ⟨237, true, (145589/1000000)⟩, ⟨37, true, (50737/250000)⟩, ⟨27, true, (64633/500000)⟩, ⟨478, true, (137341/1000000)⟩, ⟨378, true, (23667/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨79, false, (271691/500000)⟩, ⟨39, true, (349709/500000)⟩, ⟨35, true, (349709/500000)⟩, ⟨237, true, (145589/1000000)⟩, ⟨37, true, (50737/250000)⟩, ⟨27, true, (64633/500000)⟩, ⟨478, true, (137341/1000000)⟩, ⟨378, true, (23667/250000)⟩, ⟨569, true, (100073/1000000)⟩, ⟨679, true, (121693/1000000)⟩, ⟨68, true, (29197/200000)⟩, ⟨689, false, (303971/500000)⟩, ⟨57, false, (540943/1000000)⟩, ⟨179, true, (198943/1000000)⟩, ⟨169, true, (61979/500000)⟩, ⟨567, true, (66127/500000)⟩, ⟨367, true, (6223/62500)⟩, ⟨59, true, (109619/1000000)⟩, ⟨389, true, (103509/1000000)⟩, ⟨38, true, (99167/1000000)⟩, ⟨369, false, (284413/500000)⟩, ⟨578, true, (166507/1000000)⟩, ⟨358, true, (48981/500000)⟩, ⟨589, true, (108313/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 25, 30, 33, 34, 52, 53, 55, 56, 57, 58, 60, 61, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [56, 51, 15], ⟨57, true, (159127/500000)⟩⟩, ⟨.polynomial 48, [4, 27, 41], ⟨239, true, (36257/100000)⟩⟩, ⟨.polynomial 49, [48, 47, 16], ⟨129, true, (154979/500000)⟩⟩, ⟨.polynomial 50, [44, 43, 16], ⟨139, true, (384943/1000000)⟩⟩, ⟨.polynomial 63, [20, 44, 13], ⟨369, true, (314261/1000000)⟩⟩, ⟨.polynomial 51, [43, 11, 41], ⟨468, true, (323341/1000000)⟩⟩, ⟨.polynomial 58, [8, 57, 10, 62, 18], ⟨36, true, (2424/15625)⟩⟩, ⟨.polynomial 59, [0, 24, 8, 63, 40], ⟨69, true, (93613/1000000)⟩⟩]
def state47 : List Endpoint := [⟨69, true, (93613/1000000)⟩, ⟨36, true, (2424/15625)⟩, ⟨468, true, (323341/1000000)⟩, ⟨369, true, (314261/1000000)⟩, ⟨139, true, (384943/1000000)⟩, ⟨129, true, (154979/500000)⟩, ⟨239, true, (36257/100000)⟩, ⟨57, true, (159127/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 16, [32, 45, 5, 47, 36], ⟨259, true, (61159/500000)⟩⟩, ⟨.polynomial 22, [64, 49, 32, 13, 26, 16, 39], ⟨357, true, (22111/200000)⟩⟩, ⟨.polynomial 23, [61, 28, 46, 11, 20, 50, 30], ⟨78, true, (77571/500000)⟩⟩, ⟨.polynomial 60, [62, 3, 20], ⟨79, true, (154153/500000)⟩⟩, ⟨.polynomial 33, [15, 59, 2], ⟨235, true, (43643/125000)⟩⟩, ⟨.polynomial 57, [7, 24], ⟨489, true, (131187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [49, 62, 71, 19, 31, 5, 53], ⟨579, true, (99191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [49, 60, 7, 73, 14, 62, 0], ⟨567, true, (26451/200000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (26451/200000)⟩, ⟨579, true, (99191/1000000)⟩, ⟨489, true, (131187/1000000)⟩, ⟨235, true, (43643/125000)⟩, ⟨79, true, (154153/500000)⟩, ⟨78, true, (77571/500000)⟩, ⟨357, true, (22111/200000)⟩, ⟨259, true, (61159/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 6, 15, 20, 68, 12, 53], ⟨179, true, (49751/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [49, 57, 5, 21, 50, 34], ⟨57, false, (540937/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [0, 2, 69, 74, 20, 22], ⟨36, true, (77569/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [19, 28, 11, 70, 79, 22, 17], ⟨236, true, (37049/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [49, 10, 67, 23, 65, 15, 28], ⟨679, true, (24339/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [41, 0, 61, 37, 65, 15, 7], ⟨478, true, (137343/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [47, 58, 43, 6, 24, 3, 41], ⟨37, true, (202949/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [48, 59, 44, 7, 10, 3, 72], ⟨237, true, (18199/125000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (18199/125000)⟩, ⟨37, true, (202949/1000000)⟩, ⟨478, true, (137343/1000000)⟩, ⟨679, true, (24339/200000)⟩, ⟨236, true, (37049/250000)⟩, ⟨36, true, (77569/500000)⟩, ⟨57, false, (540937/1000000)⟩, ⟨179, true, (49751/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨237, true, (18199/125000)⟩, ⟨37, true, (202949/1000000)⟩, ⟨478, true, (137343/1000000)⟩, ⟨679, true, (24339/200000)⟩, ⟨36, true, (77569/500000)⟩, ⟨179, true, (49751/250000)⟩, ⟨567, true, (26451/200000)⟩, ⟨78, true, (77571/500000)⟩, ⟨357, true, (22111/200000)⟩, ⟨69, true, (93613/1000000)⟩, ⟨35, true, (349709/500000)⟩, ⟨689, false, (303971/500000)⟩, ⟨59, true, (109619/1000000)⟩, ⟨38, true, (99167/1000000)⟩, ⟨369, false, (284413/500000)⟩, ⟨578, true, (166507/1000000)⟩, ⟨358, true, (48981/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨279, true, (123981/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 5, 7, 8, 13, 14, 16, 26, 35, 41, 43, 44, 45, 46, 49, 50, 51, 55, 56, 57, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [4, 39, 28], ⟨13, true, (170569/500000)⟩⟩, ⟨.polynomial 42, [22, 2, 27], ⟨79, false, (543381/1000000)⟩⟩, ⟨.polynomial 45, [43, 38, 8], ⟨57, true, (63651/200000)⟩⟩, ⟨.polynomial 46, [39, 12, 6], ⟨79, true, (77077/250000)⟩⟩, ⟨.polynomial 65, [4, 37, 12], ⟨235, true, (349147/1000000)⟩⟩, ⟨.polynomial 48, [5, 23, 31], ⟨239, true, (362573/1000000)⟩⟩, ⟨.polynomial 50, [33, 32, 11], ⟨139, true, (96251/250000)⟩⟩, ⟨.polynomial 51, [32, 9, 30], ⟨468, true, (323343/1000000)⟩⟩]
def state50 : List Endpoint := [⟨468, true, (323343/1000000)⟩, ⟨139, true, (96251/250000)⟩, ⟨239, true, (362573/1000000)⟩, ⟨235, true, (349147/1000000)⟩, ⟨79, true, (77077/250000)⟩, ⟨57, true, (63651/200000)⟩, ⟨79, false, (543381/1000000)⟩, ⟨13, true, (170569/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 25, [18, 31, 24, 44, 21, 14, 28], ⟨367, true, (99569/1000000)⟩⟩, ⟨.polynomial 61, [17, 0, 15], ⟨356, true, (342379/1000000)⟩⟩, ⟨.polynomial 57, [2, 21], ⟨489, true, (32797/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [33, 1, 52, 15, 48, 4, 35], ⟨169, true, (61991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [34, 20, 9, 13, 49, 5, 36], ⟨179, true, (99513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [34, 39, 9, 14, 35, 25], ⟨57, false, (67617/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [0, 20, 50, 55, 54, 21], ⟨68, true, (36497/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [13, 18, 24, 51, 59, 15, 9], ⟨236, true, (74099/500000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (74099/500000)⟩, ⟨68, true, (36497/250000)⟩, ⟨57, false, (67617/125000)⟩, ⟨179, true, (99513/500000)⟩, ⟨169, true, (61991/500000)⟩, ⟨489, true, (32797/250000)⟩, ⟨356, true, (342379/1000000)⟩, ⟨367, true, (99569/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [30, 19, 42, 7, 46, 8, 5], ⟨478, true, (2146/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [34, 40, 32, 23, 12, 1, 51], ⟨237, true, (145593/1000000)⟩⟩, ⟨.polynomial 40, [54, 9], ⟨39, true, (699419/1000000)⟩⟩, ⟨.polynomial 44, [61, 26, 2], ⟨48, true, (192743/500000)⟩⟩, ⟨.polynomial 65, [2, 53, 28], ⟨235, true, (87287/250000)⟩⟩, ⟨.polynomial 47, [5, 53, 49], ⟨123, true, (167099/500000)⟩⟩, ⟨.polynomial 48, [4, 40, 48], ⟨239, true, (181287/500000)⟩⟩, ⟨.polynomial 49, [55, 54, 11], ⟨129, true, (154991/500000)⟩⟩]
def state52 : List Endpoint := [⟨129, true, (154991/500000)⟩, ⟨239, true, (181287/500000)⟩, ⟨123, true, (167099/500000)⟩, ⟨235, true, (87287/250000)⟩, ⟨48, true, (192743/500000)⟩, ⟨39, true, (699419/1000000)⟩, ⟨237, true, (145593/1000000)⟩, ⟨478, true, (2146/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨129, true, (154991/500000)⟩, ⟨239, true, (181287/500000)⟩, ⟨123, true, (167099/500000)⟩, ⟨235, true, (87287/250000)⟩, ⟨48, true, (192743/500000)⟩, ⟨39, true, (699419/1000000)⟩, ⟨478, true, (2146/15625)⟩, ⟨236, true, (74099/500000)⟩, ⟨68, true, (36497/250000)⟩, ⟨179, true, (99513/500000)⟩, ⟨79, true, (77077/250000)⟩, ⟨13, true, (170569/500000)⟩, ⟨567, true, (26451/200000)⟩, ⟨78, true, (77571/500000)⟩, ⟨357, true, (22111/200000)⟩, ⟨578, true, (166507/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 20, 23, 30, 31, 32, 39, 41, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 62, 63, 64, 66, 67, 68] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [23, 22, 9], ⟨139, true, (192513/500000)⟩⟩, ⟨.polynomial 56, [18, 23, 32, 26, 35, 0, 19], ⟨147, true, (152211/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [18, 21, 17, 14, 5, 9, 30], ⟨237, true, (72797/500000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (72797/500000)⟩, ⟨147, true, (152211/1000000)⟩, ⟨139, true, (192513/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-699419/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-170569/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-192743/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-181287/500000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-167099/500000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-154991/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-36497/250000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-72797/500000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-2146/15625),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-152211/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-77571/500000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-22111/200000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-77077/250000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (699419/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((699419/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (170569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((170569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (192743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((192743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (181287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((181287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (167099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((167099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (154991/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((154991/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (36497/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((36497/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (72797/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((72797/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (2146/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((2146/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (152211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((152211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (77571/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((77571/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (22111/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((22111/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (77077/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((77077/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((99/800),(29503/62500)), ((6213/50000),(49261/100000)), ((358451/500000),(43787/50000)), ((127301/250000),(872177/1000000)), ((127301/250000),(43787/50000)), ((132567/250000),(872177/1000000)), ((6213/50000),(28119/62500)), ((285853/1000000),(80279/125000)), ((75857/200000),(139383/200000)), ((285981/1000000),(164487/250000)), ((863689/1000000),1), ((99/800),(120453/250000)), ((148191/1000000),(31657/55000)), ((42053/50000),1)]

def box0 : Box := [((31/251),(487287/1000000)), ((31/251),(513921/1000000)), ((179217/250000),(220/251)), ((508991/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((79179/100000),1), ((31/251),(491009/1000000)), ((31/251),(31657/55000)), ((420187/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(179217/250000)⟩, ⟨0,13,true,(420187/500000)⟩, ⟨1,0,false,(487287/1000000)⟩, ⟨2,3,true,(508991/1000000)⟩, ⟨2,11,false,(491009/1000000)⟩, ⟨3,10,true,(182923/250000)⟩, ⟨4,10,true,(79179/100000)⟩, ⟨5,1,false,(513921/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(487287/1000000)), ((31/251),(99041/200000)), ((179217/250000),(220/251)), ((508991/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(34911/40000)), ((3103/25000),(515187/1000000)), ((269493/1000000),(321539/500000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((215717/250000),1), ((31/251),(491009/1000000)), ((14551/100000),(31657/55000)), ((420187/500000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(99041/200000)⟩, ⟨7,12,true,(14551/100000)⟩, ⟨8,10,true,(215717/250000)⟩, ⟨9,5,false,(34911/40000)⟩, ⟨10,6,true,(3103/25000)⟩, ⟨11,6,false,(515187/1000000)⟩, ⟨11,7,false,(321539/500000)⟩, ⟨12,7,true,(269493/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(487287/1000000)), ((31/251),(99041/200000)), ((179217/250000),(220/251)), ((508991/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(34911/40000)), ((3103/25000),(226947/500000)), ((269493/1000000),(321539/500000)), ((186181/500000),(38297/50000)), ((278647/1000000),(180427/250000)), ((215717/250000),1), ((31/251),(491009/1000000)), ((14551/100000),(31657/55000)), ((420187/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(96677/500000)⟩, ⟨14,8,false,(408801/500000)⟩, ⟨15,8,true,(186181/500000)⟩, ⟨16,9,false,(144721/200000)⟩, ⟨17,9,true,(278647/1000000)⟩, ⟨18,9,false,(180427/250000)⟩, ⟨19,6,false,(226947/500000)⟩, ⟨20,8,false,(38297/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(487287/1000000)), ((62069/500000),(99041/200000)), ((179217/250000),(21897/25000)), ((508991/1000000),(218167/250000)), ((23343/55000),(21897/25000)), ((529671/1000000),(218167/250000)), ((3103/25000),(226947/500000)), ((269493/1000000),(321539/500000)), ((186181/500000),(349823/500000)), ((278647/1000000),(133319/200000)), ((215717/250000),1), ((31/251),(491009/1000000)), ((14551/100000),(31657/55000)), ((420187/500000),1)]
def cutGroup3 : List Cut := [⟨21,8,false,(349823/500000)⟩, ⟨22,9,false,(133319/200000)⟩, ⟨23,3,false,(34911/40000)⟩, ⟨24,2,false,(21897/25000)⟩, ⟨25,4,false,(21897/25000)⟩, ⟨26,3,false,(218167/250000)⟩, ⟨27,5,false,(218167/250000)⟩, ⟨28,1,true,(62069/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1933/15625),(120797/250000)), ((31043/250000),(99041/200000)), ((358451/500000),(21897/25000)), ((508991/1000000),(218167/250000)), ((508991/1000000),(21897/25000)), ((530131/1000000),(218167/250000)), ((3103/25000),(90527/200000)), ((269493/1000000),(321539/500000)), ((186181/500000),(349823/500000)), ((278647/1000000),(133319/200000)), ((215717/250000),1), ((31/251),(491009/1000000)), ((14551/100000),(31657/55000)), ((840947/1000000),1)]
def cutGroup4 : List Cut := [⟨29,6,false,(90527/200000)⟩, ⟨30,4,true,(508991/1000000)⟩, ⟨31,5,true,(530131/1000000)⟩, ⟨32,0,true,(1933/15625)⟩, ⟨33,1,true,(31043/250000)⟩, ⟨0,2,true,(358451/500000)⟩, ⟨0,13,true,(840947/1000000)⟩, ⟨1,0,false,(120797/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1933/15625),(120797/250000)), ((31043/250000),(492919/1000000)), ((358451/500000),(875827/1000000)), ((508991/1000000),(218167/250000)), ((508991/1000000),(21897/25000)), ((530131/1000000),(43613/50000)), ((3103/25000),(90527/200000)), ((269493/1000000),(321539/500000)), ((186181/500000),(349823/500000)), ((278647/1000000),(133319/200000)), ((431803/500000),1), ((61859/500000),(60231/125000)), ((462/3125),(31657/55000)), ((840947/1000000),1)]
def cutGroup5 : List Cut := [⟨2,11,false,(243591/500000)⟩, ⟨3,11,false,(60231/125000)⟩, ⟨34,11,true,(61859/500000)⟩, ⟨6,1,false,(492919/1000000)⟩, ⟨7,12,true,(462/3125)⟩, ⟨8,2,false,(875827/1000000)⟩, ⟨8,10,true,(431803/500000)⟩, ⟨9,5,false,(43613/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1933/15625),(473487/1000000)), ((31043/250000),(492919/1000000)), ((358451/500000),(875827/1000000)), ((508991/1000000),(218167/250000)), ((508991/1000000),(21897/25000)), ((530131/1000000),(43613/50000)), ((1553/12500),(90527/200000)), ((142093/500000),(642341/1000000)), ((372721/1000000),(349823/500000)), ((142473/500000),(133319/200000)), ((431803/500000),1), ((61859/500000),(60231/125000)), ((462/3125),(31657/55000)), ((840947/1000000),1)]
def cutGroup6 : List Cut := [⟨10,6,true,(1553/12500)⟩, ⟨11,7,false,(642341/1000000)⟩, ⟨12,7,true,(2697/10000)⟩, ⟨15,0,false,(473487/1000000)⟩, ⟨15,8,true,(372721/1000000)⟩, ⟨17,9,true,(34857/125000)⟩, ⟨35,7,true,(142093/500000)⟩, ⟨36,9,true,(142473/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((61863/500000),(473487/1000000)), ((31043/250000),(492919/1000000)), ((358451/500000),(875759/1000000)), ((508991/1000000),(43613/50000)), ((508991/1000000),(875759/1000000)), ((530131/1000000),(43613/50000)), ((1553/12500),(90527/200000)), ((142093/500000),(642341/1000000)), ((94759/250000),(348637/500000)), ((142473/500000),(329413/500000)), ((431803/500000),1), ((61859/500000),(60231/125000)), ((462/3125),(31657/55000)), ((840947/1000000),1)]
def cutGroup7 : List Cut := [⟨21,8,false,(348637/500000)⟩, ⟨22,9,false,(329413/500000)⟩, ⟨37,8,true,(94759/250000)⟩, ⟨23,3,false,(43613/50000)⟩, ⟨38,4,false,(875827/1000000)⟩, ⟨39,0,true,(61863/500000)⟩, ⟨24,2,false,(875759/1000000)⟩, ⟨25,4,false,(875759/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((99/800),(473487/1000000)), ((62123/500000),(492919/1000000)), ((358451/500000),(875759/1000000)), ((127301/250000),(872239/1000000)), ((508991/1000000),(875759/1000000)), ((530251/1000000),(872239/1000000)), ((1553/12500),(450263/1000000)), ((142093/500000),(642341/1000000)), ((94759/250000),(348637/500000)), ((142473/500000),(329413/500000)), ((431803/500000),1), ((61859/500000),(60231/125000)), ((462/3125),(31657/55000)), ((42053/50000),1)]
def cutGroup8 : List Cut := [⟨26,3,false,(872239/1000000)⟩, ⟨27,5,false,(872239/1000000)⟩, ⟨28,1,true,(62123/500000)⟩, ⟨29,6,false,(450263/1000000)⟩, ⟨31,5,true,(530251/1000000)⟩, ⟨32,0,true,(99/800)⟩, ⟨0,13,true,(42053/50000)⟩, ⟨2,3,true,(127301/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((99/800),(473487/1000000)), ((62123/500000),(49261/100000)), ((358451/500000),(875759/1000000)), ((127301/250000),(872239/1000000)), ((508991/1000000),(875759/1000000)), ((530251/1000000),(872177/1000000)), ((6213/50000),(450263/1000000)), ((142093/500000),(80279/125000)), ((94759/250000),(348637/500000)), ((142473/500000),(329413/500000)), ((863689/1000000),1), ((99/800),(120453/250000)), ((148191/1000000),(31657/55000)), ((42053/50000),1)]
def cutGroup9 : List Cut := [⟨3,11,false,(120453/250000)⟩, ⟨34,11,true,(99/800)⟩, ⟨6,1,false,(49261/100000)⟩, ⟨7,12,true,(148191/1000000)⟩, ⟨8,10,true,(863689/1000000)⟩, ⟨9,5,false,(872177/1000000)⟩, ⟨10,6,true,(6213/50000)⟩, ⟨11,7,false,(80279/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((99/800),(29503/62500)), ((62123/500000),(49261/100000)), ((358451/500000),(43787/50000)), ((127301/250000),(872177/1000000)), ((508991/1000000),(875759/1000000)), ((530251/1000000),(872177/1000000)), ((6213/50000),(450263/1000000)), ((285853/1000000),(80279/125000)), ((75857/200000),(139383/200000)), ((285981/1000000),(164487/250000)), ((863689/1000000),1), ((99/800),(120453/250000)), ((148191/1000000),(31657/55000)), ((42053/50000),1)]
def cutGroup10 : List Cut := [⟨15,0,false,(29503/62500)⟩, ⟨35,7,true,(285853/1000000)⟩, ⟨36,9,true,(285981/1000000)⟩, ⟨21,8,false,(139383/200000)⟩, ⟨22,9,false,(164487/250000)⟩, ⟨37,8,true,(75857/200000)⟩, ⟨23,3,false,(872177/1000000)⟩, ⟨24,2,false,(43787/50000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,4,false,(43787/50000)⟩, ⟨28,1,true,(6213/50000)⟩, ⟨29,6,false,(28119/62500)⟩, ⟨30,4,true,(127301/250000)⟩, ⟨31,5,true,(132567/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-160944111/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((7790141207/220000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((1052696899/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-8407528377/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-54468811009/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((64449406011/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-8350481129/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17309552631/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((3265112767/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3938798447/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4322946053/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((37080357843/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (9,2,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4209160939/6250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((84996910173/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (0,4,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (3312760381/6875000000)⟩, ⟨145, false, (3051116171/6250000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (621473722613/1100000000000)⟩, ⟨258, false, (41405159/50000000)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨17, false, (104318000541/200000000000)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨48, false, (748427/1000000)⟩, ⟨14, false, (748427/1000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨29, false, (36559646807/68750000000)⟩, ⟨25, false, (4209160939/6250000000)⟩, ⟨24, false, (66915554669/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (24721971677/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (188604556241/550000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (100020685877/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (3312760381/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((3312760381/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (3051116171/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((3051116171/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,9) false (621473722613/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((621473722613/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (41405159/50000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((41405159/50000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (872177/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((872177/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (16385589299/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((16385589299/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (18787/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((18787/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (16385589299/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((16385589299/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (701/800) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((701/800))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (104318000541/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((104318000541/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (701/800) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((701/800))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (26544199133/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((26544199133/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (748427/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((748427/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (748427/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((748427/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (84996910173/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((84996910173/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (33543817/40000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((33543817/40000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (32771373049/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((32771373049/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (43787/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((43787/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41122848523/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41122848523/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (36559646807/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((36559646807/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (4209160939/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4209160939/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (66915554669/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((66915554669/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (24721971677/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-24721971677/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267876290727/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267876290727/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (17692940541/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-17692940541/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (3198883829/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3198883829/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6213/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6213/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (188604556241/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-188604556241/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (12835521819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-12835521819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (100020685877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-100020685877/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 6 7 8 9
def clause : Clause := [[(-1,[678, 39]), (-1,[789, 36]), (1,[689, 37]), (-1,[679, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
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
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 9 0 3 5 7
def clause : Clause := [[(1,[35, 179]), (-1,[357, 19]), (-1,[57, 139]), (-1,[37, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 74, 58], ⟨369, false, (163149/250000)⟩⟩, ⟨.polynomial 1, [71, 68, 33], ⟨45, true, (284887/1000000)⟩⟩, ⟨.polynomial 2, [13, 69, 61], ⟨568, false, (2761/4000)⟩⟩, ⟨.polynomial 3, [12, 62, 61], ⟨689, false, (2761/4000)⟩⟩, ⟨.polynomial 4, [9, 54, 50], ⟨147, false, (500177/1000000)⟩⟩, ⟨.polynomial 5, [81, 72, 80, 75, 20], ⟨36, true, (149637/1000000)⟩⟩, ⟨.polynomial 6, [73, 63, 71, 66, 18], ⟨68, true, (68933/500000)⟩⟩, ⟨.polynomial 7, [80, 47, 79, 48, 26], ⟨389, true, (22121/200000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (22121/200000)⟩, ⟨68, true, (68933/500000)⟩, ⟨36, true, (149637/1000000)⟩, ⟨147, false, (500177/1000000)⟩, ⟨689, false, (2761/4000)⟩, ⟨568, false, (2761/4000)⟩, ⟨45, true, (284887/1000000)⟩, ⟨369, false, (163149/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 49, 60, 50, 16], ⟨138, true, (28053/250000)⟩⟩, ⟨.polynomial 9, [74, 39, 73, 40, 24], ⟨589, true, (107637/1000000)⟩⟩, ⟨.polynomial 10, [53, 37, 49, 40, 11], ⟨359, true, (25147/200000)⟩⟩, ⟨.polynomial 11, [62, 49, 58, 53, 17], ⟨146, true, (171097/1000000)⟩⟩, ⟨.polynomial 12, [81, 58, 74, 62, 7], ⟨27, true, (103751/1000000)⟩⟩, ⟨.polynomial 13, [86, 44, 78, 54, 26], ⟨358, true, (24749/250000)⟩⟩, ⟨.polynomial 14, [82, 4, 69, 45, 25], ⟨489, true, (13491/125000)⟩⟩, ⟨.polynomial 15, [87, 42, 76, 4, 17], ⟨59, true, (55243/500000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (55243/500000)⟩, ⟨489, true, (13491/125000)⟩, ⟨358, true, (24749/250000)⟩, ⟨27, true, (103751/1000000)⟩, ⟨146, true, (171097/1000000)⟩, ⟨359, true, (25147/200000)⟩, ⟨589, true, (107637/1000000)⟩, ⟨138, true, (28053/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 8, 71, 49, 32], ⟨789, true, (56881/500000)⟩⟩, ⟨.polynomial 17, [66, 44, 62, 47, 17], ⟨259, true, (3751/31250)⟩⟩, ⟨.polynomial 18, [44, 98, 62, 93, 0, 12, 34], ⟨256, true, (13587/125000)⟩⟩, ⟨.polynomial 19, [43, 91, 2, 13, 42, 92, 15], ⟨37, true, (66001/500000)⟩⟩, ⟨.polynomial 20, [74, 90, 58, 99, 67, 96, 34], ⟨236, true, (119051/1000000)⟩⟩, ⟨.polynomial 21, [19, 59, 88, 63, 91, 60, 38], ⟨456, true, (37813/200000)⟩⟩, ⟨.polynomial 22, [89, 59, 82, 61, 88, 60, 39], ⟨567, true, (64401/500000)⟩⟩, ⟨.polynomial 23, [88, 56, 13, 3, 7, 57, 32], ⟨357, true, (50799/500000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (50799/500000)⟩, ⟨567, true, (64401/500000)⟩, ⟨456, true, (37813/200000)⟩, ⟨236, true, (119051/1000000)⟩, ⟨37, true, (66001/500000)⟩, ⟨256, true, (13587/125000)⟩, ⟨259, true, (3751/31250)⟩, ⟨789, true, (56881/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 57, 86, 64, 93, 60, 40], ⟨147, true, (73751/500000)⟩⟩, ⟨.polynomial 25, [85, 17, 49, 97, 18, 58, 24], ⟨78, true, (134309/1000000)⟩⟩, ⟨.polynomial 26, [2, 87, 92, 62, 6, 53, 44], ⟨179, true, (113693/1000000)⟩⟩, ⟨.polynomial 27, [102, 51, 13, 87, 100, 4, 38], ⟨367, true, (99257/1000000)⟩⟩, ⟨.polynomial 28, [103, 52, 4, 21, 94, 63, 25], ⟨37, true, (37847/250000)⟩⟩, ⟨.polynomial 29, [99, 96, 7], ⟨45, true, (75013/200000)⟩⟩, ⟨.polynomial 30, [100, 93, 18], ⟨14, true, (357097/1000000)⟩⟩, ⟨.polynomial 31, [98, 91, 8], ⟨57, true, (157401/500000)⟩⟩]
def state3 : List Endpoint := [⟨57, true, (157401/500000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨45, true, (75013/200000)⟩, ⟨37, true, (37847/250000)⟩, ⟨367, true, (99257/1000000)⟩, ⟨179, true, (113693/1000000)⟩, ⟨78, true, (134309/1000000)⟩, ⟨147, true, (73751/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨57, true, (157401/500000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨45, true, (75013/200000)⟩, ⟨37, true, (37847/250000)⟩, ⟨367, true, (99257/1000000)⟩, ⟨179, true, (113693/1000000)⟩, ⟨78, true, (134309/1000000)⟩, ⟨147, true, (73751/500000)⟩, ⟨357, true, (50799/500000)⟩, ⟨236, true, (119051/1000000)⟩, ⟨256, true, (13587/125000)⟩, ⟨259, true, (3751/31250)⟩, ⟨59, true, (55243/500000)⟩, ⟨489, true, (13491/125000)⟩, ⟨358, true, (24749/250000)⟩, ⟨27, true, (103751/1000000)⟩, ⟨359, true, (25147/200000)⟩, ⟨589, true, (107637/1000000)⟩, ⟨138, true, (28053/250000)⟩, ⟨36, true, (149637/1000000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (621473722613/1100000000000)⟩, ⟨258, false, (41405159/50000000)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨17, false, (104318000541/200000000000)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨29, false, (36559646807/68750000000)⟩, ⟨25, false, (4209160939/6250000000)⟩, ⟨24, false, (66915554669/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 26, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 88, 90, 92, 93, 94, 95, 97, 99, 101, 102, 105, 107, 109, 110, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [64, 60, 8], ⟨235, true, (143799/500000)⟩⟩, ⟨.polynomial 33, [10, 60, 51], ⟨123, true, (305051/1000000)⟩⟩, ⟨.polynomial 34, [51, 50, 7], ⟨139, true, (299693/1000000)⟩⟩, ⟨.polynomial 35, [7, 51, 43], ⟨369, true, (285257/1000000)⟩⟩, ⟨.polynomial 36, [62, 26], ⟨279, true, (24983/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [44, 66, 78, 20, 17, 16, 51], ⟨579, true, (99187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [44, 16, 78, 84, 74, 63, 49], ⟨169, true, (23737/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [44, 63, 73, 85, 7, 67, 1], ⟨567, true, (132871/1000000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (132871/1000000)⟩, ⟨169, true, (23737/200000)⟩, ⟨579, true, (99187/1000000)⟩, ⟨279, true, (24983/200000)⟩, ⟨369, true, (285257/1000000)⟩, ⟨139, true, (299693/1000000)⟩, ⟨123, true, (305051/1000000)⟩, ⟨235, true, (143799/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 16, 8, 11, 76, 5, 51], ⟨179, true, (167299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [43, 59, 79, 28, 21, 25, 52], ⟨569, true, (801/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [43, 6, 76, 29, 12, 65, 56], ⟨456, true, (96207/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [44, 59, 76, 14, 82, 25, 28], ⟨578, true, (166541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [44, 1, 84, 86, 45, 64, 28], ⟨369, false, (139203/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [45, 2, 85, 87, 43, 60], ⟨568, false, (311921/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [46, 3, 86, 88, 42, 27, 31], ⟨689, false, (607079/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [46, 7, 82, 87, 86, 21], ⟨68, true, (72551/500000)⟩⟩]
def state5 : List Endpoint := [⟨68, true, (72551/500000)⟩, ⟨689, false, (607079/1000000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨578, true, (166541/1000000)⟩, ⟨456, true, (96207/500000)⟩, ⟨569, true, (801/8000)⟩, ⟨179, true, (167299/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 4, 22, 16, 95, 15, 79], ⟨237, true, (122827/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [46, 59, 84, 87, 96, 15, 0], ⟨236, true, (136127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [44, 26, 78, 1, 74, 14, 8], ⟨679, true, (117957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [44, 69, 78, 1, 30, 35, 62], ⟨569, true, (2537/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [44, 27, 78, 81, 83, 73, 38], ⟨378, true, (11881/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [8, 2, 69, 25, 74, 65, 34], ⟨478, true, (126727/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [8, 63, 10, 14, 98, 41, 97], ⟨37, true, (203369/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [9, 64, 11, 15, 94, 7], ⟨78, true, (28439/200000)⟩⟩]
def state6 : List Endpoint := [⟨78, true, (28439/200000)⟩, ⟨37, true, (203369/1000000)⟩, ⟨478, true, (126727/1000000)⟩, ⟨378, true, (11881/125000)⟩, ⟨569, true, (2537/25000)⟩, ⟨679, true, (117957/1000000)⟩, ⟨236, true, (136127/1000000)⟩, ⟨237, true, (122827/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨78, true, (28439/200000)⟩, ⟨37, true, (203369/1000000)⟩, ⟨478, true, (126727/1000000)⟩, ⟨378, true, (11881/125000)⟩, ⟨569, true, (2537/25000)⟩, ⟨679, true, (117957/1000000)⟩, ⟨236, true, (136127/1000000)⟩, ⟨689, false, (607079/1000000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨578, true, (166541/1000000)⟩, ⟨456, true, (96207/500000)⟩, ⟨179, true, (167299/1000000)⟩, ⟨567, true, (132871/1000000)⟩, ⟨169, true, (23737/200000)⟩, ⟨279, true, (24983/200000)⟩, ⟨235, true, (143799/500000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨367, true, (99257/1000000)⟩, ⟨59, true, (55243/500000)⟩, ⟨358, true, (24749/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (621473722613/1100000000000)⟩, ⟨258, false, (41405159/50000000)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨25, false, (4209160939/6250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 19, 23, 25, 28, 36, 38, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [8, 39, 10, 13, 16, 6, 58], ⟨237, true, (133523/1000000)⟩⟩, ⟨.polynomial 37, [58, 25], ⟨249, true, (48771/125000)⟩⟩, ⟨.polynomial 38, [61, 20], ⟨35, true, (699107/1000000)⟩⟩, ⟨.polynomial 39, [62, 21], ⟨39, true, (699107/1000000)⟩⟩, ⟨.polynomial 40, [38, 5, 48], ⟨79, false, (542227/1000000)⟩⟩, ⟨.polynomial 1, [71, 69, 16], ⟨45, true, (189207/500000)⟩⟩, ⟨.polynomial 41, [70, 65, 19], ⟨57, true, (318871/1000000)⟩⟩, ⟨.polynomial 42, [13, 61, 53], ⟨123, true, (322127/1000000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (322127/1000000)⟩, ⟨57, true, (318871/1000000)⟩, ⟨45, true, (189207/500000)⟩, ⟨79, false, (542227/1000000)⟩, ⟨39, true, (699107/1000000)⟩, ⟨35, true, (699107/1000000)⟩, ⟨249, true, (48771/125000)⟩, ⟨237, true, (133523/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [7, 23, 52], ⟨239, true, (175719/500000)⟩⟩, ⟨.polynomial 44, [63, 61, 23], ⟨129, true, (60937/200000)⟩⟩, ⟨.polynomial 45, [55, 54, 22], ⟨139, true, (353299/1000000)⟩⟩, ⟨.polynomial 46, [52, 13, 50], ⟨468, true, (312727/1000000)⟩⟩, ⟨.polynomial 47, [9, 71, 13, 76, 44], ⟨36, true, (31619/200000)⟩⟩, ⟨.polynomial 48, [0, 32, 9, 77, 49], ⟨69, true, (23547/250000)⟩⟩, ⟨.polynomial 6, [78, 14, 77, 73, 46], ⟨68, true, (36621/250000)⟩⟩, ⟨.polynomial 7, [82, 63, 11, 64, 52], ⟨389, true, (55591/500000)⟩⟩]
def state8 : List Endpoint := [⟨389, true, (55591/500000)⟩, ⟨68, true, (36621/250000)⟩, ⟨69, true, (23547/250000)⟩, ⟨36, true, (31619/200000)⟩, ⟨468, true, (312727/1000000)⟩, ⟨139, true, (353299/1000000)⟩, ⟨129, true, (60937/200000)⟩, ⟨239, true, (175719/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [8, 65, 74, 66, 45], ⟨138, true, (118331/1000000)⟩⟩, ⟨.polynomial 9, [80, 59, 36, 60, 50], ⟨589, true, (110029/1000000)⟩⟩, ⟨.polynomial 15, [14, 58, 78, 39, 41], ⟨59, true, (55587/500000)⟩⟩, ⟨.polynomial 17, [17, 59, 9, 61, 41], ⟨259, true, (134109/1000000)⟩⟩, ⟨.polynomial 18, [24, 90, 72, 17, 0, 7, 54], ⟨256, true, (114067/1000000)⟩⟩, ⟨.polynomial 49, [24, 2, 5, 14, 65, 84, 57], ⟨789, true, (126249/1000000)⟩⟩, ⟨.polynomial 21, [16, 68, 86, 72, 88, 69, 57], ⟨456, true, (6323/31250)⟩⟩, ⟨.polynomial 22, [87, 68, 82, 70, 16, 69, 58], ⟨567, true, (6723/50000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (6723/50000)⟩, ⟨456, true, (6323/31250)⟩, ⟨789, true, (126249/1000000)⟩, ⟨256, true, (114067/1000000)⟩, ⟨259, true, (134109/1000000)⟩, ⟨59, true, (55587/500000)⟩, ⟨589, true, (110029/1000000)⟩, ⟨138, true, (118331/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [87, 68, 6, 25, 5, 27, 54], ⟨357, true, (27813/250000)⟩⟩, ⟨.polynomial 24, [42, 69, 86, 73, 90, 14, 59], ⟨147, true, (164403/1000000)⟩⟩, ⟨.polynomial 25, [85, 10, 65, 22, 11, 70, 35], ⟨78, true, (79901/500000)⟩⟩, ⟨.polynomial 27, [24, 66, 47, 86, 94, 3, 58], ⟨367, true, (50231/500000)⟩⟩, ⟨.polynomial 50, [98, 6, 19, 1, 96, 31, 62], ⟨278, true, (112593/1000000)⟩⟩, ⟨.polynomial 29, [95, 93, 6], ⟨45, true, (24271/62500)⟩⟩, ⟨.polynomial 31, [94, 89, 6], ⟨57, true, (16023/50000)⟩⟩, ⟨.polynomial 51, [90, 17, 36], ⟨79, true, (61029/200000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (61029/200000)⟩, ⟨57, true, (16023/50000)⟩, ⟨45, true, (24271/62500)⟩, ⟨278, true, (112593/1000000)⟩, ⟨367, true, (50231/500000)⟩, ⟨78, true, (79901/500000)⟩, ⟨147, true, (164403/1000000)⟩, ⟨357, true, (27813/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [31, 87, 7], ⟨235, true, (13511/40000)⟩⟩, ⟨.polynomial 52, [8, 5, 9], ⟨356, true, (173087/500000)⟩⟩, ⟨.polynomial 35, [6, 78, 39], ⟨369, true, (311419/1000000)⟩⟩, ⟨.polynomial 53, [74, 40, 13], ⟨689, true, (168603/500000)⟩⟩, ⟨.polynomial 54, [24, 43], ⟨489, true, (25429/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [75, 16, 101, 106, 97, 27, 77], ⟨169, true, (122231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [74, 4, 102, 25, 34, 19], ⟨69, true, (11789/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 14, 8, 40, 99, 28, 79], ⟨179, true, (188251/1000000)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (188251/1000000)⟩, ⟨69, true, (11789/125000)⟩, ⟨169, true, (122231/1000000)⟩, ⟨489, true, (25429/200000)⟩, ⟨689, true, (168603/500000)⟩, ⟨369, true, (311419/1000000)⟩, ⟨356, true, (173087/500000)⟩, ⟨235, true, (13511/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨179, true, (188251/1000000)⟩, ⟨69, true, (11789/125000)⟩, ⟨169, true, (122231/1000000)⟩, ⟨489, true, (25429/200000)⟩, ⟨689, true, (168603/500000)⟩, ⟨369, true, (311419/1000000)⟩, ⟨235, true, (13511/40000)⟩, ⟨79, true, (61029/200000)⟩, ⟨57, true, (16023/50000)⟩, ⟨45, true, (24271/62500)⟩, ⟨278, true, (112593/1000000)⟩, ⟨367, true, (50231/500000)⟩, ⟨78, true, (79901/500000)⟩, ⟨147, true, (164403/1000000)⟩, ⟨567, true, (6723/50000)⟩, ⟨789, true, (126249/1000000)⟩, ⟨259, true, (134109/1000000)⟩, ⟨59, true, (55587/500000)⟩, ⟨589, true, (110029/1000000)⟩, ⟨138, true, (118331/1000000)⟩, ⟨36, true, (31619/200000)⟩, ⟨468, true, (312727/1000000)⟩, ⟨239, true, (175719/500000)⟩, ⟨79, false, (542227/1000000)⟩, ⟨35, true, (699107/1000000)⟩, ⟨249, true, (48771/125000)⟩, ⟨37, true, (203369/1000000)⟩, ⟨679, true, (117957/1000000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨279, true, (24983/200000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨358, true, (24749/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (41405159/50000000)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 27, 28, 31, 35, 37, 38, 41, 45, 48, 49, 55, 57, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [45, 5, 1, 20, 9, 61, 52], ⟨456, true, (20619/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [46, 55, 8, 27, 73, 33, 19], ⟨578, true, (167657/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [46, 1, 75, 77, 43, 5, 20], ⟨689, false, (604123/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [46, 17, 71, 76, 75, 15], ⟨68, true, (2337/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 2, 16, 12, 81, 10, 71], ⟨237, true, (137639/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [28, 32, 6, 73, 82, 0, 27], ⟨236, true, (14509/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [47, 10, 7, 2, 15, 59, 58], ⟨456, true, (206653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [45, 63, 71, 1, 23, 40, 57], ⟨569, true, (103477/1000000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (103477/1000000)⟩, ⟨456, true, (206653/1000000)⟩, ⟨236, true, (14509/100000)⟩, ⟨237, true, (137639/1000000)⟩, ⟨68, true, (2337/15625)⟩, ⟨689, false, (604123/1000000)⟩, ⟨578, true, (167657/1000000)⟩, ⟨456, true, (20619/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [45, 21, 71, 74, 75, 67, 27], ⟨378, true, (95701/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [45, 7, 19, 74, 71, 1, 13], ⟨679, true, (2437/20000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [39, 0, 64, 21, 69, 31, 13], ⟨478, true, (135859/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [39, 60, 9, 25, 35, 31, 87], ⟨37, true, (25811/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 27, 2, 61, 6, 79, 34], ⟨237, true, (14367/100000)⟩⟩, ⟨.polynomial 38, [81, 24], ⟨35, true, (87539/125000)⟩⟩, ⟨.polynomial 39, [82, 25], ⟨39, true, (87539/125000)⟩⟩, ⟨.polynomial 40, [60, 3, 69], ⟨79, false, (134777/250000)⟩⟩]
def state13 : List Endpoint := [⟨79, false, (134777/250000)⟩, ⟨39, true, (87539/125000)⟩, ⟨35, true, (87539/125000)⟩, ⟨237, true, (14367/100000)⟩, ⟨37, true, (25811/125000)⟩, ⟨478, true, (135859/1000000)⟩, ⟨679, true, (2437/20000)⟩, ⟨378, true, (95701/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [91, 89, 9], ⟨45, true, (392653/1000000)⟩⟩, ⟨.polynomial 42, [11, 81, 73], ⟨123, true, (33109/100000)⟩⟩, ⟨.polynomial 43, [5, 48, 72], ⟨239, true, (72317/200000)⟩⟩, ⟨.polynomial 44, [83, 81, 21], ⟨129, true, (308231/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 20], ⟨139, true, (374251/1000000)⟩⟩, ⟨.polynomial 46, [72, 10, 70], ⟨468, true, (321859/1000000)⟩⟩, ⟨.polynomial 47, [8, 90, 10, 95, 65], ⟨36, true, (39713/250000)⟩⟩, ⟨.polynomial 48, [0, 40, 8, 96, 70], ⟨69, true, (11817/125000)⟩⟩]
def state14 : List Endpoint := [⟨69, true, (11817/125000)⟩, ⟨36, true, (39713/250000)⟩, ⟨468, true, (321859/1000000)⟩, ⟨139, true, (374251/1000000)⟩, ⟨129, true, (308231/1000000)⟩, ⟨239, true, (72317/200000)⟩, ⟨123, true, (33109/100000)⟩, ⟨45, true, (392653/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨69, true, (11817/125000)⟩, ⟨36, true, (39713/250000)⟩, ⟨468, true, (321859/1000000)⟩, ⟨139, true, (374251/1000000)⟩, ⟨129, true, (308231/1000000)⟩, ⟨239, true, (72317/200000)⟩, ⟨123, true, (33109/100000)⟩, ⟨45, true, (392653/1000000)⟩, ⟨79, false, (134777/250000)⟩, ⟨39, true, (87539/125000)⟩, ⟨35, true, (87539/125000)⟩, ⟨237, true, (14367/100000)⟩, ⟨37, true, (25811/125000)⟩, ⟨679, true, (2437/20000)⟩, ⟨378, true, (95701/1000000)⟩, ⟨569, true, (103477/1000000)⟩, ⟨68, true, (2337/15625)⟩, ⟨689, false, (604123/1000000)⟩, ⟨57, true, (16023/50000)⟩, ⟨59, true, (55587/500000)⟩, ⟨249, true, (48771/125000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨279, true, (24983/200000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨358, true, (24749/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21, 32, 41, 49, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [68, 50, 9, 51, 40], ⟨389, true, (55659/500000)⟩⟩, ⟨.polynomial 8, [7, 52, 60, 53, 33], ⟨138, true, (119603/1000000)⟩⟩, ⟨.polynomial 9, [66, 46, 21, 47, 38], ⟨589, true, (110123/1000000)⟩⟩, ⟨.polynomial 15, [12, 45, 64, 29, 31], ⟨59, true, (13917/125000)⟩⟩, ⟨.polynomial 17, [24, 46, 8, 48, 31], ⟨259, true, (134793/1000000)⟩⟩, ⟨.polynomial 49, [19, 1, 4, 23, 51, 69, 44], ⟨789, true, (126601/1000000)⟩⟩, ⟨.polynomial 22, [71, 53, 66, 55, 24, 54, 44], ⟨567, true, (26937/200000)⟩⟩, ⟨.polynomial 23, [71, 53, 4, 19, 3, 21, 40], ⟨357, true, (111767/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (111767/1000000)⟩, ⟨567, true, (26937/200000)⟩, ⟨789, true, (126601/1000000)⟩, ⟨259, true, (134793/1000000)⟩, ⟨59, true, (13917/125000)⟩, ⟨589, true, (110123/1000000)⟩, ⟨138, true, (119603/1000000)⟩, ⟨389, true, (55659/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [32, 54, 70, 58, 74, 11, 45], ⟨147, true, (166727/1000000)⟩⟩, ⟨.polynomial 25, [69, 8, 50, 18, 25, 55, 31], ⟨78, true, (160541/1000000)⟩⟩, ⟨.polynomial 27, [20, 51, 35, 70, 78, 3, 44], ⟨367, true, (100617/1000000)⟩⟩, ⟨.polynomial 31, [76, 71, 4], ⟨57, true, (64137/200000)⟩⟩, ⟨.polynomial 51, [72, 12, 25], ⟨79, true, (154693/500000)⟩⟩, ⟨.polynomial 52, [5, 2, 6], ⟨356, true, (347069/1000000)⟩⟩, ⟨.polynomial 35, [3, 60, 27], ⟨369, true, (315467/1000000)⟩⟩, ⟨.polynomial 53, [56, 28, 9], ⟨689, true, (341451/1000000)⟩⟩]
def state16 : List Endpoint := [⟨689, true, (341451/1000000)⟩, ⟨369, true, (315467/1000000)⟩, ⟨356, true, (347069/1000000)⟩, ⟨79, true, (154693/500000)⟩, ⟨57, true, (64137/200000)⟩, ⟨367, true, (100617/1000000)⟩, ⟨78, true, (160541/1000000)⟩, ⟨147, true, (166727/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [18, 33], ⟨489, true, (32947/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [56, 3, 82, 18, 26, 13], ⟨69, true, (18913/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 4, 83, 19, 79, 21, 60], ⟨169, true, (122867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 11, 7, 31, 80, 22, 61], ⟨179, true, (19599/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [57, 5, 2, 21, 27, 73, 64], ⟨456, true, (837/4000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [58, 67, 8, 33, 85, 46, 18], ⟨578, true, (167721/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [58, 1, 87, 89, 55, 5, 19], ⟨689, false, (150869/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [58, 16, 83, 88, 87, 13], ⟨68, true, (74849/500000)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (74849/500000)⟩, ⟨689, false, (150869/250000)⟩, ⟨578, true, (167721/1000000)⟩, ⟨456, true, (837/4000)⟩, ⟨179, true, (19599/100000)⟩, ⟨169, true, (122867/1000000)⟩, ⟨69, true, (18913/200000)⟩, ⟨489, true, (32947/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [32, 37, 6, 84, 93, 35, 29], ⟨236, true, (7411/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [58, 9, 7, 1, 32, 70, 69], ⟨456, true, (104883/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [57, 18, 83, 37, 80, 11, 41], ⟨679, true, (61267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 75, 83, 2, 22, 53, 69], ⟨569, true, (51787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 19, 83, 86, 87, 79, 26], ⟨378, true, (23959/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [51, 2, 75, 18, 80, 31, 12], ⟨478, true, (138233/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [51, 71, 8, 23, 40, 31, 98], ⟨37, true, (206877/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 25, 4, 72, 6, 90, 36], ⟨237, true, (5839/40000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (5839/40000)⟩, ⟨37, true, (206877/1000000)⟩, ⟨478, true, (138233/1000000)⟩, ⟨378, true, (23959/250000)⟩, ⟨569, true, (51787/500000)⟩, ⟨679, true, (61267/500000)⟩, ⟨456, true, (104883/500000)⟩, ⟨236, true, (7411/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨237, true, (5839/40000)⟩, ⟨37, true, (206877/1000000)⟩, ⟨478, true, (138233/1000000)⟩, ⟨378, true, (23959/250000)⟩, ⟨569, true, (51787/500000)⟩, ⟨679, true, (61267/500000)⟩, ⟨456, true, (104883/500000)⟩, ⟨236, true, (7411/50000)⟩, ⟨68, true, (74849/500000)⟩, ⟨689, false, (150869/250000)⟩, ⟨179, true, (19599/100000)⟩, ⟨169, true, (122867/1000000)⟩, ⟨57, true, (64137/200000)⟩, ⟨367, true, (100617/1000000)⟩, ⟨59, true, (13917/125000)⟩, ⟨249, true, (48771/125000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨279, true, (24983/200000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨358, true, (24749/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 20, 21, 28, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [55, 13], ⟨35, true, (700467/1000000)⟩⟩, ⟨.polynomial 39, [56, 14], ⟨39, true, (700467/1000000)⟩⟩, ⟨.polynomial 40, [34, 3, 43], ⟨79, false, (538719/1000000)⟩⟩, ⟨.polynomial 1, [65, 63, 9], ⟨45, true, (197883/500000)⟩⟩, ⟨.polynomial 42, [11, 55, 47], ⟨123, true, (16711/50000)⟩⟩, ⟨.polynomial 43, [5, 23, 46], ⟨239, true, (36389/100000)⟩⟩, ⟨.polynomial 44, [57, 55, 17], ⟨129, true, (308867/1000000)⟩⟩, ⟨.polynomial 45, [49, 48, 17], ⟨139, true, (38199/100000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (38199/100000)⟩, ⟨129, true, (308867/1000000)⟩, ⟨239, true, (36389/100000)⟩, ⟨123, true, (16711/50000)⟩, ⟨45, true, (197883/500000)⟩, ⟨79, false, (538719/1000000)⟩, ⟨39, true, (700467/1000000)⟩, ⟨35, true, (700467/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [46, 10, 44], ⟨468, true, (324233/1000000)⟩⟩, ⟨.polynomial 47, [8, 64, 10, 69, 39], ⟨36, true, (39737/250000)⟩⟩, ⟨.polynomial 48, [0, 24, 8, 70, 44], ⟨69, true, (47297/500000)⟩⟩, ⟨.polynomial 7, [74, 56, 9, 57, 46], ⟨389, true, (13917/125000)⟩⟩, ⟨.polynomial 8, [7, 58, 66, 59, 39], ⟨138, true, (120047/1000000)⟩⟩, ⟨.polynomial 9, [72, 52, 27, 53, 44], ⟨589, true, (22029/200000)⟩⟩, ⟨.polynomial 15, [12, 51, 70, 35, 37], ⟨59, true, (111357/1000000)⟩⟩, ⟨.polynomial 17, [30, 52, 8, 54, 37], ⟨259, true, (33729/250000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (33729/250000)⟩, ⟨59, true, (111357/1000000)⟩, ⟨589, true, (22029/200000)⟩, ⟨138, true, (120047/1000000)⟩, ⟨389, true, (13917/125000)⟩, ⟨69, true, (47297/500000)⟩, ⟨36, true, (39737/250000)⟩, ⟨468, true, (324233/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [19, 1, 4, 28, 57, 75, 50], ⟨789, true, (1979/15625)⟩⟩, ⟨.polynomial 22, [77, 59, 72, 61, 29, 60, 50], ⟨567, true, (134717/1000000)⟩⟩, ⟨.polynomial 23, [77, 59, 4, 19, 3, 21, 46], ⟨357, true, (699/6250)⟩⟩, ⟨.polynomial 24, [38, 60, 76, 64, 80, 11, 51], ⟨147, true, (33517/200000)⟩⟩, ⟨.polynomial 25, [75, 8, 56, 18, 28, 61, 37], ⟨78, true, (10037/62500)⟩⟩, ⟨.polynomial 27, [20, 57, 41, 76, 84, 3, 50], ⟨367, true, (100637/1000000)⟩⟩, ⟨.polynomial 31, [82, 77, 4], ⟨57, true, (320717/1000000)⟩⟩, ⟨.polynomial 51, [78, 12, 28], ⟨79, true, (19383/62500)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (19383/62500)⟩, ⟨57, true, (320717/1000000)⟩, ⟨367, true, (100637/1000000)⟩, ⟨78, true, (10037/62500)⟩, ⟨147, true, (33517/200000)⟩, ⟨357, true, (699/6250)⟩, ⟨567, true, (134717/1000000)⟩, ⟨789, true, (1979/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [5, 2, 6], ⟨356, true, (173597/500000)⟩⟩, ⟨.polynomial 35, [3, 66, 30], ⟨369, true, (316171/1000000)⟩⟩, ⟨.polynomial 53, [62, 31, 9], ⟨689, true, (34219/100000)⟩⟩, ⟨.polynomial 54, [18, 36], ⟨489, true, (26593/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [62, 3, 88, 18, 26, 13], ⟨69, true, (47299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 4, 89, 19, 85, 21, 66], ⟨169, true, (123689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 11, 7, 31, 86, 22, 67], ⟨179, true, (39767/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [63, 5, 2, 21, 27, 79, 70], ⟨456, true, (52669/250000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (52669/250000)⟩, ⟨179, true, (39767/200000)⟩, ⟨169, true, (123689/1000000)⟩, ⟨69, true, (47299/500000)⟩, ⟨489, true, (26593/200000)⟩, ⟨689, true, (34219/100000)⟩, ⟨369, true, (316171/1000000)⟩, ⟨356, true, (173597/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [64, 73, 8, 33, 91, 52, 18], ⟨578, true, (41933/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [64, 1, 93, 95, 61, 5, 19], ⟨689, false, (37707/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [64, 16, 89, 94, 93, 13], ⟨68, true, (149707/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [32, 40, 6, 90, 99, 35, 29], ⟨236, true, (74533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 9, 7, 1, 32, 76, 75], ⟨456, true, (42247/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [63, 18, 89, 37, 86, 11, 41], ⟨679, true, (7667/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [63, 81, 89, 2, 22, 59, 75], ⟨569, true, (12949/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 19, 89, 92, 93, 85, 26], ⟨378, true, (23971/250000)⟩⟩]
def state23 : List Endpoint := [⟨378, true, (23971/250000)⟩, ⟨569, true, (12949/125000)⟩, ⟨679, true, (7667/62500)⟩, ⟨456, true, (42247/200000)⟩, ⟨236, true, (74533/500000)⟩, ⟨68, true, (149707/1000000)⟩, ⟨689, false, (37707/62500)⟩, ⟨578, true, (41933/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨378, true, (23971/250000)⟩, ⟨569, true, (12949/125000)⟩, ⟨679, true, (7667/62500)⟩, ⟨456, true, (42247/200000)⟩, ⟨236, true, (74533/500000)⟩, ⟨68, true, (149707/1000000)⟩, ⟨689, false, (37707/62500)⟩, ⟨578, true, (41933/250000)⟩, ⟨179, true, (39767/200000)⟩, ⟨169, true, (123689/1000000)⟩, ⟨489, true, (26593/200000)⟩, ⟨57, true, (320717/1000000)⟩, ⟨367, true, (100637/1000000)⟩, ⟨567, true, (134717/1000000)⟩, ⟨789, true, (1979/15625)⟩, ⟨59, true, (111357/1000000)⟩, ⟨36, true, (39737/250000)⟩, ⟨468, true, (324233/1000000)⟩, ⟨239, true, (36389/100000)⟩, ⟨35, true, (700467/1000000)⟩, ⟨249, true, (48771/125000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨279, true, (24983/200000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨358, true, (24749/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨13, false, (32771373049/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨34, false, (41122848523/50000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267876290727/500000000000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨345, true, (6213/50000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 17, 18, 22, 23, 25, 30, 31, 34, 39, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [22, 2, 46, 12, 51, 17, 10], ⟨478, true, (34711/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [22, 42, 8, 14, 20, 17, 69], ⟨37, true, (103463/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 16, 4, 43, 6, 61, 20], ⟨237, true, (146527/1000000)⟩⟩, ⟨.polynomial 38, [63, 15], ⟨35, true, (700487/1000000)⟩⟩, ⟨.polynomial 39, [64, 16], ⟨39, true, (700487/1000000)⟩⟩, ⟨.polynomial 40, [42, 3, 51], ⟨79, false, (53867/100000)⟩⟩, ⟨.polynomial 1, [73, 71, 9], ⟨45, true, (79447/200000)⟩⟩, ⟨.polynomial 42, [11, 63, 55], ⟨123, true, (167533/500000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (167533/500000)⟩, ⟨45, true, (79447/200000)⟩, ⟨79, false, (53867/100000)⟩, ⟨39, true, (700487/1000000)⟩, ⟨35, true, (700487/1000000)⟩, ⟨237, true, (146527/1000000)⟩, ⟨37, true, (103463/500000)⟩, ⟨478, true, (34711/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [5, 31, 54], ⟨239, true, (182221/500000)⟩⟩, ⟨.polynomial 44, [65, 63, 18], ⟨129, true, (309689/1000000)⟩⟩, ⟨.polynomial 45, [57, 56, 18], ⟨139, true, (76967/200000)⟩⟩, ⟨.polynomial 46, [54, 10, 52], ⟨468, true, (81211/250000)⟩⟩, ⟨.polynomial 47, [8, 72, 10, 77, 47], ⟨36, true, (1987/12500)⟩⟩, ⟨.polynomial 48, [0, 28, 8, 78, 52], ⟨69, true, (94601/1000000)⟩⟩, ⟨.polynomial 7, [82, 64, 9, 65, 54], ⟨389, true, (55669/500000)⟩⟩, ⟨.polynomial 8, [7, 66, 74, 67, 47], ⟨138, true, (120167/1000000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (120167/1000000)⟩, ⟨389, true, (55669/500000)⟩, ⟨69, true, (94601/1000000)⟩, ⟨36, true, (1987/12500)⟩, ⟨468, true, (81211/250000)⟩, ⟨139, true, (76967/200000)⟩, ⟨129, true, (309689/1000000)⟩, ⟨239, true, (182221/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 9, [80, 60, 31, 61, 52], ⟨589, true, (27537/250000)⟩⟩, ⟨.polynomial 15, [12, 59, 78, 43, 45], ⟨59, true, (348/3125)⟩⟩, ⟨.polynomial 17, [38, 60, 8, 62, 45], ⟨259, true, (67537/500000)⟩⟩, ⟨.polynomial 49, [19, 1, 4, 30, 65, 83, 58], ⟨789, true, (126667/1000000)⟩⟩, ⟨.polynomial 22, [85, 67, 80, 69, 31, 68, 58], ⟨567, true, (67361/500000)⟩⟩, ⟨.polynomial 23, [85, 67, 4, 19, 3, 21, 54], ⟨357, true, (55927/500000)⟩⟩, ⟨.polynomial 24, [46, 68, 84, 72, 88, 11, 59], ⟨147, true, (1679/10000)⟩⟩, ⟨.polynomial 25, [83, 8, 64, 18, 28, 69, 45], ⟨78, true, (160597/1000000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (160597/1000000)⟩, ⟨147, true, (1679/10000)⟩, ⟨357, true, (55927/500000)⟩, ⟨567, true, (67361/500000)⟩, ⟨789, true, (126667/1000000)⟩, ⟨259, true, (67537/500000)⟩, ⟨59, true, (348/3125)⟩, ⟨589, true, (27537/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [20, 65, 49, 84, 92, 3, 58], ⟨367, true, (100639/1000000)⟩⟩, ⟨.polynomial 31, [90, 85, 4], ⟨57, true, (160361/500000)⟩⟩, ⟨.polynomial 51, [86, 12, 28], ⟨79, true, (310273/1000000)⟩⟩, ⟨.polynomial 52, [5, 2, 6], ⟨356, true, (69443/200000)⟩⟩, ⟨.polynomial 35, [3, 74, 30], ⟨369, true, (316311/1000000)⟩⟩, ⟨.polynomial 53, [70, 31, 9], ⟨689, true, (342339/1000000)⟩⟩, ⟨.polynomial 54, [18, 36], ⟨489, true, (133267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [70, 3, 96, 18, 26, 13], ⟨69, true, (47301/500000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (47301/500000)⟩, ⟨489, true, (133267/1000000)⟩, ⟨689, true, (342339/1000000)⟩, ⟨369, true, (316311/1000000)⟩, ⟨356, true, (69443/200000)⟩, ⟨79, true, (310273/1000000)⟩, ⟨57, true, (160361/500000)⟩, ⟨367, true, (100639/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 4, 97, 19, 93, 21, 74], ⟨169, true, (123991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 11, 7, 31, 94, 22, 75], ⟨179, true, (99939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [71, 5, 2, 21, 27, 87, 78], ⟨456, true, (211281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 81, 8, 33, 99, 60, 18], ⟨578, true, (167733/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [72, 1, 101, 103, 69, 5, 19], ⟨689, false, (60327/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [31, 39, 5, 97, 106, 34, 28], ⟨236, true, (9329/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [71, 8, 6, 43, 31, 83, 82], ⟨456, true, (10593/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [70, 17, 96, 36, 93, 10, 40], ⟨679, true, (122701/1000000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (122701/1000000)⟩, ⟨456, true, (10593/50000)⟩, ⟨236, true, (9329/62500)⟩, ⟨689, false, (60327/100000)⟩, ⟨578, true, (167733/1000000)⟩, ⟨456, true, (211281/1000000)⟩, ⟨179, true, (99939/500000)⟩, ⟨169, true, (123991/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨679, true, (122701/1000000)⟩, ⟨456, true, (10593/50000)⟩, ⟨236, true, (9329/62500)⟩, ⟨689, false, (60327/100000)⟩, ⟨578, true, (167733/1000000)⟩, ⟨179, true, (99939/500000)⟩, ⟨169, true, (123991/1000000)⟩, ⟨69, true, (47301/500000)⟩, ⟨489, true, (133267/1000000)⟩, ⟨57, true, (160361/500000)⟩, ⟨367, true, (100639/1000000)⟩, ⟨78, true, (160597/1000000)⟩, ⟨147, true, (1679/10000)⟩, ⟨567, true, (67361/500000)⟩, ⟨789, true, (126667/1000000)⟩, ⟨259, true, (67537/500000)⟩, ⟨59, true, (348/3125)⟩, ⟨589, true, (27537/250000)⟩, ⟨138, true, (120167/1000000)⟩, ⟨389, true, (55669/500000)⟩, ⟨36, true, (1987/12500)⟩, ⟨468, true, (81211/250000)⟩, ⟨239, true, (182221/500000)⟩, ⟨35, true, (700487/1000000)⟩, ⟨68, true, (149707/1000000)⟩, ⟨249, true, (48771/125000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨279, true, (24983/200000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨358, true, (24749/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨58, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 36, 45, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [34, 50, 56, 2, 15, 31, 44], ⟨569, true, (51807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [34, 13, 56, 59, 60, 53, 19], ⟨378, true, (11987/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [29, 2, 50, 12, 54, 23, 10], ⟨478, true, (139001/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [29, 46, 7, 16, 26, 23, 71], ⟨37, true, (206933/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [7, 18, 4, 47, 6, 63, 26], ⟨237, true, (146659/1000000)⟩⟩, ⟨.polynomial 38, [65, 15], ⟨35, true, (700489/1000000)⟩⟩, ⟨.polynomial 40, [47, 2, 54], ⟨79, false, (538663/1000000)⟩⟩, ⟨.polynomial 1, [74, 72, 8], ⟨45, true, (19893/50000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (19893/50000)⟩, ⟨79, false, (538663/1000000)⟩, ⟨35, true, (700489/1000000)⟩, ⟨237, true, (146659/1000000)⟩, ⟨37, true, (206933/1000000)⟩, ⟨478, true, (139001/1000000)⟩, ⟨378, true, (11987/125000)⟩, ⟨569, true, (51807/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [3, 36, 56], ⟨239, true, (182287/500000)⟩⟩, ⟨.polynomial 44, [65, 63, 15], ⟨129, true, (309991/1000000)⟩⟩, ⟨.polynomial 45, [59, 58, 15], ⟨139, true, (192939/500000)⟩⟩, ⟨.polynomial 46, [56, 8, 54], ⟨468, true, (325001/1000000)⟩⟩, ⟨.polynomial 47, [6, 72, 8, 77, 51], ⟨36, true, (158961/1000000)⟩⟩, ⟨.polynomial 17, [38, 57, 3, 59, 45], ⟨259, true, (135133/1000000)⟩⟩, ⟨.polynomial 49, [12, 30, 33, 23, 62, 78, 56], ⟨789, true, (126669/1000000)⟩⟩, ⟨.polynomial 23, [79, 63, 32, 11, 31, 13, 52], ⟨357, true, (6991/62500)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (6991/62500)⟩, ⟨789, true, (126669/1000000)⟩, ⟨259, true, (135133/1000000)⟩, ⟨36, true, (158961/1000000)⟩, ⟨468, true, (325001/1000000)⟩, ⟨139, true, (192939/500000)⟩, ⟨129, true, (309991/1000000)⟩, ⟨239, true, (182287/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [10, 59, 46, 76, 84, 29, 54], ⟨367, true, (629/6250)⟩⟩, ⟨.polynomial 52, [1, 0, 30], ⟨356, true, (173609/500000)⟩⟩, ⟨.polynomial 35, [1, 66, 18], ⟨369, true, (316341/1000000)⟩⟩, ⟨.polynomial 53, [62, 19, 4], ⟨689, true, (34237/100000)⟩⟩, ⟨.polynomial 54, [8, 23], ⟨489, true, (26669/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 3, 86, 8, 82, 10, 65], ⟨169, true, (62051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 6, 31, 18, 83, 11, 66], ⟨179, true, (10013/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [63, 24, 88, 90, 60, 2, 40], ⟨689, false, (603259/1000000)⟩⟩]
def state31 : List Endpoint := [⟨689, false, (603259/1000000)⟩, ⟨179, true, (10013/50000)⟩, ⟨169, true, (62051/500000)⟩, ⟨489, true, (26669/200000)⟩, ⟨689, true, (34237/100000)⟩, ⟨369, true, (316341/1000000)⟩, ⟨356, true, (173609/500000)⟩, ⟨367, true, (629/6250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [17, 24, 31, 84, 93, 19, 15], ⟨236, true, (14931/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 5, 32, 49, 17, 72, 71], ⟨456, true, (42423/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [61, 10, 83, 21, 80, 7, 25], ⟨679, true, (122711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 77, 83, 2, 13, 58, 71], ⟨569, true, (103623/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [55, 1, 76, 11, 80, 16, 7], ⟨478, true, (139041/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [5, 14, 2, 72, 4, 88, 20], ⟨237, true, (14669/100000)⟩⟩, ⟨.polynomial 38, [90, 13], ⟨35, true, (70049/100000)⟩⟩, ⟨.polynomial 39, [91, 14], ⟨39, true, (70049/100000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (70049/100000)⟩, ⟨35, true, (70049/100000)⟩, ⟨237, true, (14669/100000)⟩, ⟨478, true, (139041/1000000)⟩, ⟨569, true, (103623/1000000)⟩, ⟨679, true, (122711/1000000)⟩, ⟨456, true, (42423/200000)⟩, ⟨236, true, (14931/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨39, true, (70049/100000)⟩, ⟨35, true, (70049/100000)⟩, ⟨237, true, (14669/100000)⟩, ⟨478, true, (139041/1000000)⟩, ⟨569, true, (103623/1000000)⟩, ⟨679, true, (122711/1000000)⟩, ⟨456, true, (42423/200000)⟩, ⟨236, true, (14931/100000)⟩, ⟨689, false, (603259/1000000)⟩, ⟨179, true, (10013/50000)⟩, ⟨169, true, (62051/500000)⟩, ⟨356, true, (173609/500000)⟩, ⟨367, true, (629/6250)⟩, ⟨357, true, (6991/62500)⟩, ⟨789, true, (126669/1000000)⟩, ⟨36, true, (158961/1000000)⟩, ⟨79, false, (538663/1000000)⟩, ⟨37, true, (206933/1000000)⟩, ⟨578, true, (167733/1000000)⟩, ⟨69, true, (47301/500000)⟩, ⟨57, true, (160361/500000)⟩, ⟨78, true, (160597/1000000)⟩, ⟨567, true, (67361/500000)⟩, ⟨59, true, (348/3125)⟩, ⟨589, true, (27537/250000)⟩, ⟨249, true, (48771/125000)⟩, ⟨568, false, (311921/500000)⟩, ⟨369, false, (139203/250000)⟩, ⟨279, true, (24983/200000)⟩, ⟨14, true, (357097/1000000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨124, false, (872177/1000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨234, false, (16385589299/25000000000)⟩, ⟨89, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨45, false, (84996910173/125000000000)⟩, ⟨39, false, (33543817/40000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (17692940541/68750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3198883829/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12835521819/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 25, 28, 36, 39, 41, 43, 45, 48, 49, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [7, 53, 47], ⟨123, true, (33531/100000)⟩⟩, ⟨.polynomial 43, [3, 29, 46], ⟨239, true, (72921/200000)⟩⟩, ⟨.polynomial 44, [55, 53, 12], ⟨129, true, (155051/500000)⟩⟩, ⟨.polynomial 45, [49, 48, 12], ⟨139, true, (19313/50000)⟩⟩, ⟨.polynomial 55, [16, 49, 9], ⟨369, true, (316351/1000000)⟩⟩, ⟨.polynomial 46, [48, 8, 46], ⟨468, true, (325041/1000000)⟩⟩, ⟨.polynomial 8, [5, 55, 62, 56, 41], ⟨138, true, (120201/1000000)⟩⟩, ⟨.polynomial 17, [32, 49, 4, 51, 38], ⟨259, true, (67577/500000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (67577/500000)⟩, ⟨138, true, (120201/1000000)⟩, ⟨468, true, (325041/1000000)⟩, ⟨369, true, (316351/1000000)⟩, ⟨139, true, (19313/50000)⟩, ⟨129, true, (155051/500000)⟩, ⟨239, true, (72921/200000)⟩, ⟨123, true, (33531/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [37, 53, 67, 56, 71, 4, 47], ⟨147, true, (84029/500000)⟩⟩, ⟨.polynomial 54, [3, 17], ⟨489, true, (26673/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 21, 72, 25, 68, 6, 52], ⟨169, true, (124143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 24, 31, 28, 69, 7, 53], ⟨179, true, (501/2500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [50, 18, 74, 76, 48, 2, 36], ⟨689, false, (75407/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [29, 18, 32, 70, 79, 15, 11], ⟨236, true, (149321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [48, 27, 68, 16, 65, 9, 18], ⟨679, true, (61357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [48, 62, 68, 1, 7, 45, 57], ⟨569, true, (51813/500000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (51813/500000)⟩, ⟨679, true, (61357/500000)⟩, ⟨236, true, (149321/1000000)⟩, ⟨689, false, (75407/125000)⟩, ⟨179, true, (501/2500)⟩, ⟨169, true, (124143/1000000)⟩, ⟨489, true, (26673/200000)⟩, ⟨147, true, (84029/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 7, 68, 71, 72, 65, 9], ⟨378, true, (959/10000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [44, 2, 62, 29, 66, 11, 7], ⟨478, true, (139051/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 59, 36, 40, 19, 33, 83], ⟨37, true, (103467/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [6, 33, 4, 60, 5, 75, 17], ⟨237, true, (146697/1000000)⟩⟩, ⟨.polynomial 40, [59, 1, 65], ⟨79, false, (269331/500000)⟩⟩, ⟨.polynomial 43, [1, 49, 66], ⟨239, true, (91153/250000)⟩⟩, ⟨.polynomial 44, [75, 73, 11], ⟨129, true, (310143/1000000)⟩⟩, ⟨.polynomial 45, [69, 68, 11], ⟨139, true, (483/1250)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (483/1250)⟩, ⟨129, true, (310143/1000000)⟩, ⟨239, true, (91153/250000)⟩, ⟨79, false, (269331/500000)⟩, ⟨237, true, (146697/1000000)⟩, ⟨37, true, (103467/500000)⟩, ⟨478, true, (139051/1000000)⟩, ⟨378, true, (959/10000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨139, true, (483/1250)⟩, ⟨129, true, (310143/1000000)⟩, ⟨239, true, (91153/250000)⟩, ⟨79, false, (269331/500000)⟩, ⟨237, true, (146697/1000000)⟩, ⟨37, true, (103467/500000)⟩, ⟨478, true, (139051/1000000)⟩, ⟨378, true, (959/10000)⟩, ⟨569, true, (51813/500000)⟩, ⟨679, true, (61357/500000)⟩, ⟨689, false, (75407/125000)⟩, ⟨39, true, (70049/100000)⟩, ⟨35, true, (70049/100000)⟩, ⟨367, true, (629/6250)⟩, ⟨789, true, (126669/1000000)⟩, ⟨69, true, (47301/500000)⟩, ⟨57, true, (160361/500000)⟩, ⟨78, true, (160597/1000000)⟩, ⟨567, true, (67361/500000)⟩, ⟨59, true, (348/3125)⟩, ⟨589, true, (27537/250000)⟩, ⟨249, true, (48771/125000)⟩, ⟨369, false, (139203/250000)⟩, ⟨359, true, (25147/200000)⟩, ⟨149, false, (3312760381/6875000000)⟩, ⟨123, false, (16385589299/25000000000)⟩, ⟨235, false, (18787/25000)⟩, ⟨89, false, (701/800)⟩, ⟨57, false, (26544199133/50000000000)⟩, ⟨35, false, (43787/50000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 24, 25, 36, 38, 43, 44, 45, 46, 47, 48, 49, 51, 54, 55, 57, 58, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 90] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [13, 34, 9], ⟨369, true, (158177/500000)⟩⟩, ⟨.polynomial 46, [33, 7, 31], ⟨468, true, (325051/1000000)⟩⟩, ⟨.polynomial 47, [14, 44, 7, 49, 30], ⟨36, true, (79481/500000)⟩⟩, ⟨.polynomial 17, [24, 34, 4, 36, 27], ⟨259, true, (67581/500000)⟩⟩, ⟨.polynomial 23, [50, 38, 24, 9, 23, 11, 31], ⟨357, true, (111857/1000000)⟩⟩, ⟨.polynomial 52, [0, 18, 23], ⟨356, true, (347219/1000000)⟩⟩, ⟨.polynomial 54, [4, 16], ⟨489, true, (13337/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [36, 2, 23, 12, 50, 7, 38], ⟨179, true, (200451/1000000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (200451/1000000)⟩, ⟨489, true, (13337/100000)⟩, ⟨356, true, (347219/1000000)⟩, ⟨357, true, (111857/1000000)⟩, ⟨259, true, (67581/500000)⟩, ⟨36, true, (79481/500000)⟩, ⟨468, true, (325051/1000000)⟩, ⟨369, true, (158177/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [11, 17, 23, 50, 57, 12, 10], ⟨236, true, (37331/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [35, 4, 49, 13, 47, 8, 17], ⟨679, true, (24543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [35, 46, 49, 1, 6, 33, 41], ⟨569, true, (103627/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [33, 1, 45, 24, 48, 9, 4], ⟨478, true, (69527/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [22, 26, 2, 42, 3, 53, 14], ⟨237, true, (146699/1000000)⟩⟩, ⟨.polynomial 56, [61, 30, 1], ⟨48, true, (392651/1000000)⟩⟩, ⟨.polynomial 42, [5, 53, 50], ⟨123, true, (83831/250000)⟩⟩, ⟨.polynomial 45, [50, 49, 7], ⟨139, true, (386451/1000000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (386451/1000000)⟩, ⟨123, true, (83831/250000)⟩, ⟨48, true, (392651/1000000)⟩, ⟨237, true, (146699/1000000)⟩, ⟨478, true, (69527/500000)⟩, ⟨569, true, (103627/1000000)⟩, ⟨679, true, (24543/200000)⟩, ⟨236, true, (37331/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨139, true, (386451/1000000)⟩, ⟨123, true, (83831/250000)⟩, ⟨48, true, (392651/1000000)⟩, ⟨237, true, (146699/1000000)⟩, ⟨569, true, (103627/1000000)⟩, ⟨679, true, (24543/200000)⟩, ⟨356, true, (347219/1000000)⟩, ⟨357, true, (111857/1000000)⟩, ⟨36, true, (79481/500000)⟩, ⟨39, true, (70049/100000)⟩, ⟨367, true, (629/6250)⟩, ⟨69, true, (47301/500000)⟩, ⟨235, false, (18787/25000)⟩, ⟨35, false, (43787/50000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 6, 10, 11, 13, 27, 29, 31, 42, 45, 46, 47, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 55, [10, 16, 5], ⟨369, true, (63271/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [14, 7, 29, 9, 25, 1, 16], ⟨169, true, (124163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [14, 9, 23, 5, 21, 1, 6], ⟨679, true, (30679/250000)⟩⟩, ⟨.polynomial 57, [26, 14, 0], ⟨79, true, (155159/500000)⟩⟩, ⟨.polynomial 44, [24, 23, 2], ⟨129, true, (310163/1000000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (310163/1000000)⟩, ⟨79, true, (155159/500000)⟩, ⟨679, true, (30679/250000)⟩, ⟨169, true, (124163/1000000)⟩, ⟨369, true, (63271/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-70049/100000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-392651/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-83831/250000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-310163/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-155159/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (70049/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((70049/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (392651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((392651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (83831/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((83831/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (310163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((310163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (155159/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((155159/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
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

def terminalBox : Box := [((12377/100000),(94293/200000)), ((62153/500000),(491089/1000000)), ((71813/100000),(437847/500000)), ((516421/1000000),(174373/200000)), ((516421/1000000),(437847/500000)), ((265151/500000),(174373/200000)), ((62153/500000),(7028/15625)), ((286213/1000000),(320951/500000)), ((190969/500000),(696803/1000000)), ((57243/200000),(131493/200000)), ((172961/200000),1), ((12377/100000),(95331/200000)), ((149913/1000000),(31657/55000)), ((842343/1000000),1)]

def box0 : Box := [((99/800),(29503/62500)), ((6213/50000),(491273/1000000)), ((71813/100000),(43787/50000)), ((516401/1000000),(872177/1000000)), ((127301/250000),(43787/50000)), ((132567/250000),(871903/1000000)), ((6213/50000),(28119/62500)), ((285853/1000000),(80279/125000)), ((75857/200000),(139383/200000)), ((285981/1000000),(164487/250000)), ((864753/1000000),1), ((99/800),(239763/500000)), ((4679/31250),(31657/55000)), ((421149/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(71813/100000)⟩, ⟨0,13,true,(421149/500000)⟩, ⟨1,3,true,(516401/1000000)⟩, ⟨1,11,false,(239763/500000)⟩, ⟨2,1,false,(491273/1000000)⟩, ⟨3,12,true,(4679/31250)⟩, ⟨4,10,true,(864753/1000000)⟩, ⟨5,5,false,(871903/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((99/800),(29473/62500)), ((6213/50000),(491273/1000000)), ((71813/100000),(43787/50000)), ((516401/1000000),(872177/1000000)), ((127301/250000),(43787/50000)), ((132567/250000),(871903/1000000)), ((62153/500000),(28119/62500)), ((286131/1000000),(320973/500000)), ((381893/1000000),(13937/20000)), ((35769/125000),(657733/1000000)), ((864753/1000000),1), ((99/800),(239763/500000)), ((4679/31250),(31657/55000)), ((421149/500000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(62153/500000)⟩, ⟨7,7,false,(320973/500000)⟩, ⟨8,0,false,(29473/62500)⟩, ⟨9,7,true,(286131/1000000)⟩, ⟨10,9,true,(35769/125000)⟩, ⟨11,8,false,(13937/20000)⟩, ⟨12,8,true,(381893/1000000)⟩, ⟨13,9,false,(657733/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12377/100000),(29473/62500)), ((62153/500000),(491273/1000000)), ((71813/100000),(437847/500000)), ((516401/1000000),(871903/1000000)), ((516401/1000000),(437847/500000)), ((265151/500000),(871903/1000000)), ((62153/500000),(449839/1000000)), ((286131/1000000),(320973/500000)), ((381893/1000000),(13937/20000)), ((35769/125000),(657733/1000000)), ((864753/1000000),1), ((99/800),(239763/500000)), ((4679/31250),(31657/55000)), ((421149/500000),1)]
def cutGroup2 : List Cut := [⟨14,3,false,(871903/1000000)⟩, ⟨15,2,false,(437847/500000)⟩, ⟨16,4,false,(437847/500000)⟩, ⟨17,1,true,(62153/500000)⟩, ⟨18,6,false,(449839/1000000)⟩, ⟨19,4,true,(516401/1000000)⟩, ⟨20,5,true,(265151/500000)⟩, ⟨21,0,true,(12377/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12377/100000),(29473/62500)), ((62153/500000),(245553/500000)), ((71813/100000),(437847/500000)), ((516401/1000000),(871903/1000000)), ((516401/1000000),(437847/500000)), ((265151/500000),(174373/200000)), ((62153/500000),(449839/1000000)), ((286131/1000000),(320973/500000)), ((381893/1000000),(13937/20000)), ((35769/125000),(657733/1000000)), ((172961/200000),1), ((12377/100000),(95331/200000)), ((74949/500000),(31657/55000)), ((842343/1000000),1)]
def cutGroup3 : List Cut := [⟨0,13,true,(842343/1000000)⟩, ⟨1,11,false,(119813/250000)⟩, ⟨22,11,false,(95331/200000)⟩, ⟨23,11,true,(12377/100000)⟩, ⟨2,1,false,(245553/500000)⟩, ⟨3,12,true,(74949/500000)⟩, ⟨4,10,true,(172961/200000)⟩, ⟨5,5,false,(174373/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12377/100000),(117873/250000)), ((62153/500000),(245553/500000)), ((71813/100000),(437847/500000)), ((516401/1000000),(174373/200000)), ((516401/1000000),(437847/500000)), ((265151/500000),(174373/200000)), ((62153/500000),(449839/1000000)), ((286193/1000000),(320951/500000)), ((190969/500000),(696803/1000000)), ((286199/1000000),(263/400)), ((172961/200000),1), ((12377/100000),(95331/200000)), ((74949/500000),(31657/55000)), ((842343/1000000),1)]
def cutGroup4 : List Cut := [⟨7,7,false,(320951/500000)⟩, ⟨8,0,false,(117873/250000)⟩, ⟨9,7,true,(286193/1000000)⟩, ⟨10,9,true,(286199/1000000)⟩, ⟨11,8,false,(696803/1000000)⟩, ⟨12,8,true,(190969/500000)⟩, ⟨13,9,false,(263/400)⟩, ⟨14,3,false,(174373/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12377/100000),(94293/200000)), ((62153/500000),(491089/1000000)), ((71813/100000),(437847/500000)), ((516421/1000000),(174373/200000)), ((516401/1000000),(437847/500000)), ((265151/500000),(174373/200000)), ((62153/500000),(7028/15625)), ((286213/1000000),(320951/500000)), ((190969/500000),(696803/1000000)), ((57243/200000),(131493/200000)), ((172961/200000),1), ((12377/100000),(95331/200000)), ((149913/1000000),(31657/55000)), ((842343/1000000),1)]
def cutGroup5 : List Cut := [⟨18,6,false,(7028/15625)⟩, ⟨1,3,true,(516421/1000000)⟩, ⟨2,1,false,(491089/1000000)⟩, ⟨3,12,true,(149913/1000000)⟩, ⟨8,0,false,(94293/200000)⟩, ⟨9,7,true,(286213/1000000)⟩, ⟨10,9,true,(57243/200000)⟩, ⟨13,9,false,(131493/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨19,4,true,(516421/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmpm
