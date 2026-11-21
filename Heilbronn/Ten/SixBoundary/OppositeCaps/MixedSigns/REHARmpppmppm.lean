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

/-! The scalar contradiction of the HA/RE route Rmpppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmppm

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht5 (by rfl)
  let tb15 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,3)]), (1,[(2,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,7,9⟩
def clause : Clause := [[(-1,[24, 279]), (1,[27, 249]), (-1,[29, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(-1,[234, 269]), (1,[236, 249]), (-1,[239, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(-1,[236, 379]), (1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,2,3,6⟩
def clause : Clause := [[(-1,[27, 367]), (1,[37, 267]), (-1,[67, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(1,[237, 179]), (-1,[127, 379]), (-1,[279, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨9,0,2,3,6⟩
def clause : Clause := [[(-1,[29, 369]), (-1,[39, 269]), (1,[69, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨9,2,3,4,6⟩
def clause : Clause := [[(1,[239, 469]), (-1,[249, 369]), (-1,[269, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(1,[249, 579]), (-1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨9,2,4,6,8⟩
def clause : Clause := [[(-1,[249, 689]), (-1,[269, 489]), (1,[289, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 3 6 7 8 9
def clause : Clause := [[(-1,[678, 39]), (-1,[789, 36]), (1,[689, 37]), (-1,[679, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(-1,[236, 47]), (-1,[367, 24]), (1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(1,[236, 49]), (-1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 7 2 3 6 9
def clause : Clause := [[(1,[236, 79]), (-1,[369, 27]), (-1,[269, 37]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (1,[469, 237]), (-1,[269, 347]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 2 3 6 9
def clause : Clause := [[(1,[236, 479]), (-1,[369, 247]), (-1,[269, 347]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (-1,[239, 67]), (1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(-1,[234, 678]), (-1,[348, 267]), (1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 7 2 3 8 9
def clause : Clause := [[(-1,[238, 679]), (-1,[389, 267]), (1,[289, 367]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 2 4 6 9
def clause : Clause := [[(-1,[246, 789]), (1,[469, 278]), (-1,[269, 478]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (9,4,8,3,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,3,4,6,8⟩
def clause : Clause := [[(1,[234, 268]), (-1,[236, 248]), (-1,[238, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (-1,[36, 269]), (1,[69, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(-1,[236, 467]), (-1,[246, 367]), (1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,2,6,8⟩
def clause : Clause := [[(-1,[27, 678]), (-1,[67, 278]), (1,[78, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(1,[237, 789]), (-1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (1,[367, 478]), (-1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(1,[36, 279]), (-1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (-1,[678, 29]), (-1,[78, 269]), (1,[68, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 0 2 4 7
def clause : Clause := [[(-1,[24, 137]), (-1,[247, 13]), (-1,[47, 123]), (1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(-1,[267, 389]), (-1,[678, 239]), (1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(1,[234, 789]), (-1,[348, 279]), (-1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(-1,[236, 378]), (1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(-1,[236, 678]), (-1,[267, 368]), (1,[268, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(1,[367, 789]), (-1,[378, 679]), (-1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨8,2,3,6,7⟩
def clause : Clause := [[(-1,[238, 678]), (-1,[268, 378]), (1,[278, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(-1,[239, 679]), (-1,[269, 379]), (1,[279, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 7 2 3 8 9
def clause : Clause := [[(-1,[238, 79]), (-1,[389, 27]), (1,[289, 37]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [[(-1,[27, 389]), (1,[278, 39]), (-1,[78, 239]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 7 8 0 2 6 9
def clause : Clause := [[(-1,[26, 789]), (-1,[269, 78]), (1,[69, 278]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 2) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,4,8,3,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 28], ⟨267, false, (153139/1000000)⟩⟩, ⟨.polynomial 0, [6, 40], ⟨367, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [7, 40, 28], ⟨236, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [8, 54, 41], ⟨369, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [9, 41, 28], ⟨237, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [9, 51, 46], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [9, 53, 44], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [78, 65, 76, 72, 22], ⟨28, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨28, true, (103239/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨147, false, (100899/200000)⟩, ⟨237, false, (380989/1000000)⟩, ⟨369, false, (566989/1000000)⟩, ⟨236, false, (380989/1000000)⟩, ⟨367, false, (153139/1000000)⟩, ⟨267, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [79, 63, 76, 72, 22], ⟨29, true, (110897/1000000)⟩⟩, ⟨.polynomial 7, [79, 46, 0, 55, 12], ⟨27, true, (3143/31250)⟩⟩, ⟨.polynomial 8, [62, 55, 60, 58, 12], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 9, [0, 49, 60, 58, 14], ⟨236, true, (116189/500000)⟩⟩, ⟨.polynomial 9, [9, 15, 1, 50, 61], ⟨246, false, (46669/100000)⟩⟩, ⟨.polynomial 10, [63, 57, 62, 58, 14], ⟨234, true, (147273/1000000)⟩⟩, ⟨.polynomial 11, [62, 52, 61, 54, 17], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [62, 51, 60, 53, 18], ⟨268, true, (230777/1000000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (230777/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (147273/1000000)⟩, ⟨246, false, (46669/100000)⟩, ⟨236, true, (116189/500000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨27, true, (3143/31250)⟩, ⟨29, true, (110897/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [87, 48, 82, 66, 23], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 14, [67, 51, 66, 52, 25], ⟨389, true, (64003/500000)⟩⟩, ⟨.polynomial 15, [6, 42, 67, 46, 14], ⟨237, true, (37987/250000)⟩⟩, ⟨.polynomial 16, [77, 41, 76, 42, 31], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 17, [87, 48, 74, 8, 19], ⟨36, true, (197599/1000000)⟩⟩, ⟨.polynomial 18, [88, 40, 75, 6, 20], ⟨16, true, (59587/500000)⟩⟩, ⟨.polynomial 19, [89, 40, 76, 6, 21], ⟨68, true, (98313/500000)⟩⟩, ⟨.polynomial 20, [70, 42, 8, 44, 22], ⟨146, true, (23213/100000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (23213/100000)⟩, ⟨68, true, (98313/500000)⟩, ⟨16, true, (59587/500000)⟩, ⟨36, true, (197599/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨237, true, (37987/250000)⟩, ⟨389, true, (64003/500000)⟩, ⟨38, true, (243/2500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [14, 52, 78, 5, 23], ⟨37, true, (30671/200000)⟩⟩, ⟨.polynomial 22, [87, 66, 81, 71, 19], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 23, [1, 44, 80, 51, 24], ⟨78, true, (149609/1000000)⟩⟩, ⟨.polynomial 24, [8, 48, 73, 55, 26], ⟨347, true, (74377/500000)⟩⟩, ⟨.polynomial 25, [69, 52, 65, 58, 23], ⟨179, true, (8513/62500)⟩⟩, ⟨.polynomial 26, [10, 47, 68, 54, 27], ⟨278, true, (74377/500000)⟩⟩, ⟨.polynomial 27, [76, 48, 0, 51, 29], ⟨478, true, (29363/200000)⟩⟩, ⟨.polynomial 28, [77, 48, 68, 52, 30], ⟨479, true, (28239/125000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (28239/125000)⟩, ⟨478, true, (29363/200000)⟩, ⟨278, true, (74377/500000)⟩, ⟨179, true, (8513/62500)⟩, ⟨347, true, (74377/500000)⟩, ⟨78, true, (149609/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨37, true, (30671/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [15, 55, 90, 67, 43], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 30, [94, 13, 86, 56, 43], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 31, [25, 63, 89, 83, 47], ⟨129, true, (711/6250)⟩⟩, ⟨.polynomial 32, [26, 61, 99, 73, 40], ⟨69, true, (31701/250000)⟩⟩, ⟨.polynomial 33, [85, 58, 78, 70, 39], ⟨359, true, (141889/1000000)⟩⟩, ⟨.polynomial 34, [42, 30, 75, 71, 81], ⟨369, false, (518643/1000000)⟩⟩, ⟨.polynomial 35, [75, 20, 74, 62, 43], ⟨789, true, (133143/1000000)⟩⟩, ⟨.polynomial 36, [81, 7, 76, 61, 42], ⟨579, true, (50757/500000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (50757/500000)⟩, ⟨789, true, (133143/1000000)⟩, ⟨369, false, (518643/1000000)⟩, ⟨359, true, (141889/1000000)⟩, ⟨69, true, (31701/250000)⟩, ⟨129, true, (711/6250)⟩, ⟨489, true, (107401/1000000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [82, 6, 76, 62, 43], ⟨589, true, (107823/1000000)⟩⟩, ⟨.polynomial 38, [42, 34, 79, 7, 85], ⟨689, false, (124553/200000)⟩⟩, ⟨.polynomial 39, [60, 106, 3, 21, 59, 25, 0], ⟨37, true, (80199/500000)⟩⟩, ⟨.polynomial 40, [31, 105, 71, 113, 24, 106, 42], ⟨34, true, (25177/62500)⟩⟩, ⟨.polynomial 41, [70, 114, 82, 0, 93, 107, 41], ⟨49, true, (472051/1000000)⟩⟩, ⟨.polynomial 42, [63, 0, 6, 108, 61, 107, 56], ⟨679, true, (27301/250000)⟩⟩, ⟨.polynomial 43, [72, 20, 84, 3, 95, 100, 43], ⟨79, true, (141943/500000)⟩⟩, ⟨.polynomial 44, [7, 30, 71, 105, 10, 20, 56], ⟨357, true, (109113/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (109113/1000000)⟩, ⟨79, true, (141943/500000)⟩, ⟨679, true, (27301/250000)⟩, ⟨49, true, (472051/1000000)⟩, ⟨34, true, (25177/62500)⟩, ⟨37, true, (80199/500000)⟩, ⟨689, false, (124553/200000)⟩, ⟨589, true, (107823/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨357, true, (109113/1000000)⟩, ⟨79, true, (141943/500000)⟩, ⟨679, true, (27301/250000)⟩, ⟨689, false, (124553/200000)⟩, ⟨589, true, (107823/1000000)⟩, ⟨789, true, (133143/1000000)⟩, ⟨369, false, (518643/1000000)⟩, ⟨359, true, (141889/1000000)⟩, ⟨69, true, (31701/250000)⟩, ⟨129, true, (711/6250)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (29363/200000)⟩, ⟨179, true, (8513/62500)⟩, ⟨347, true, (74377/500000)⟩, ⟨78, true, (149609/1000000)⟩, ⟨146, true, (23213/100000)⟩, ⟨68, true, (98313/500000)⟩, ⟨16, true, (59587/500000)⟩, ⟨36, true, (197599/1000000)⟩, ⟨389, true, (64003/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨268, true, (230777/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (147273/1000000)⟩, ⟨246, false, (46669/100000)⟩, ⟨236, true, (116189/500000)⟩, ⟨29, true, (110897/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨236, false, (380989/1000000)⟩, ⟨367, false, (153139/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 6, 7, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 45, 46, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 90, 91, 92, 94, 95, 96, 97, 98, 102, 103, 106, 107, 108, 110, 111, 112, 115, 116, 117, 119] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [73, 55, 69, 57, 72, 56, 42], ⟨567, true, (14257/125000)⟩⟩, ⟨.polynomial 46, [63, 55, 61, 58, 62, 57, 37], ⟨569, true, (28053/200000)⟩⟩, ⟨.polynomial 47, [67, 52, 62, 15, 65, 55, 30], ⟨237, true, (206787/1000000)⟩⟩, ⟨.polynomial 48, [75, 22, 17, 10, 74, 53, 44], ⟨578, true, (72369/500000)⟩⟩, ⟨.polynomial 49, [73, 23, 48, 80, 20, 54, 10], ⟨78, true, (36531/200000)⟩⟩, ⟨.polynomial 50, [56, 69, 65, 18, 72, 52, 34], ⟨479, true, (273821/1000000)⟩⟩, ⟨.polynomial 51, [86, 8, 73, 75, 32, 59, 47], ⟨267, true, (25321/250000)⟩⟩, ⟨.polynomial 52, [30, 51, 65, 0, 75, 54, 37], ⟨248, true, (3241/15625)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (3241/15625)⟩, ⟨267, true, (25321/250000)⟩, ⟨479, true, (273821/1000000)⟩, ⟨78, true, (36531/200000)⟩, ⟨578, true, (72369/500000)⟩, ⟨237, true, (206787/1000000)⟩, ⟨569, true, (28053/200000)⟩, ⟨567, true, (14257/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [76, 10, 27, 1, 75, 52, 40], ⟨367, true, (20003/200000)⟩⟩, ⟨.polynomial 54, [59, 25, 10, 61, 85, 53, 12], ⟨37, true, (87697/500000)⟩⟩, ⟨.polynomial 55, [75, 15, 70, 21, 73, 54, 38], ⟨278, true, (22863/100000)⟩⟩, ⟨.polynomial 56, [84, 80, 10], ⟨57, true, (37507/125000)⟩⟩, ⟨.polynomial 57, [29, 81, 57], ⟨17, true, (152587/500000)⟩⟩, ⟨.polynomial 58, [82, 21, 15], ⟨79, true, (20563/62500)⟩⟩, ⟨.polynomial 59, [39, 49, 74], ⟨369, false, (427611/1000000)⟩⟩, ⟨.polynomial 60, [79, 8, 62], ⟨246, true, (71821/250000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (71821/250000)⟩, ⟨369, false, (427611/1000000)⟩, ⟨79, true, (20563/62500)⟩, ⟨17, true, (152587/500000)⟩, ⟨57, true, (37507/125000)⟩, ⟨278, true, (22863/100000)⟩, ⟨37, true, (87697/500000)⟩, ⟨367, true, (20003/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [40, 9, 63], ⟨247, false, (136203/500000)⟩⟩, ⟨.polynomial 61, [1, 50, 77], ⟨469, false, (496211/1000000)⟩⟩, ⟨.polynomial 62, [80, 78, 16], ⟨259, true, (65253/200000)⟩⟩, ⟨.polynomial 63, [12, 79, 21], ⟨279, true, (4742/15625)⟩⟩, ⟨.polynomial 64, [41, 80, 52], ⟨689, false, (276359/500000)⟩⟩, ⟨.polynomial 65, [21, 12, 20], ⟨356, true, (20199/62500)⟩⟩, ⟨.polynomial 66, [77, 72, 34], ⟨139, true, (10069/31250)⟩⟩, ⟨.polynomial 67, [14, 8, 25], ⟨379, false, (27299/125000)⟩⟩]
def state8 : List Endpoint := [⟨379, false, (27299/125000)⟩, ⟨139, true, (10069/31250)⟩, ⟨356, true, (20199/62500)⟩, ⟨689, false, (276359/500000)⟩, ⟨279, true, (4742/15625)⟩, ⟨259, true, (65253/200000)⟩, ⟨469, false, (496211/1000000)⟩, ⟨247, false, (136203/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 67, [15, 74, 26], ⟨369, true, (302219/1000000)⟩⟩, ⟨.polynomial 68, [72, 36, 69], ⟨468, true, (66563/200000)⟩⟩, ⟨.polynomial 69, [25, 22, 70], ⟨568, true, (175897/500000)⟩⟩, ⟨.polynomial 70, [24, 10], ⟨234, true, (151723/1000000)⟩⟩, ⟨.polynomial 71, [22, 4], ⟨349, true, (43073/200000)⟩⟩, ⟨.polynomial 72, [3, 8], ⟨489, true, (152997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 8, 103, 48, 100, 7, 76], ⟨169, true, (2933/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 31, 19, 21, 101, 8, 77], ⟨179, true, (85733/500000)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (85733/500000)⟩, ⟨169, true, (2933/25000)⟩, ⟨489, true, (152997/1000000)⟩, ⟨349, true, (43073/200000)⟩, ⟨234, true, (151723/1000000)⟩, ⟨568, true, (175897/500000)⟩, ⟨468, true, (66563/200000)⟩, ⟨369, true, (302219/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨179, true, (85733/500000)⟩, ⟨169, true, (2933/25000)⟩, ⟨489, true, (152997/1000000)⟩, ⟨349, true, (43073/200000)⟩, ⟨234, true, (151723/1000000)⟩, ⟨568, true, (175897/500000)⟩, ⟨468, true, (66563/200000)⟩, ⟨369, true, (302219/1000000)⟩, ⟨279, true, (4742/15625)⟩, ⟨259, true, (65253/200000)⟩, ⟨469, false, (496211/1000000)⟩, ⟨246, true, (71821/250000)⟩, ⟨79, true, (20563/62500)⟩, ⟨17, true, (152587/500000)⟩, ⟨57, true, (37507/125000)⟩, ⟨278, true, (22863/100000)⟩, ⟨37, true, (87697/500000)⟩, ⟨367, true, (20003/200000)⟩, ⟨248, true, (3241/15625)⟩, ⟨267, true, (25321/250000)⟩, ⟨479, true, (273821/1000000)⟩, ⟨78, true, (36531/200000)⟩, ⟨567, true, (14257/125000)⟩, ⟨357, true, (109113/1000000)⟩, ⟨679, true, (27301/250000)⟩, ⟨589, true, (107823/1000000)⟩, ⟨789, true, (133143/1000000)⟩, ⟨129, true, (711/6250)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (23213/100000)⟩, ⟨68, true, (98313/500000)⟩, ⟨36, true, (197599/1000000)⟩, ⟨389, true, (64003/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨236, true, (116189/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 34, 36, 37, 41, 42, 47, 48, 50, 51, 52, 54, 57, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [47, 55, 12, 16, 69, 28, 25], ⟨578, true, (165899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [46, 6, 31, 71, 49, 29], ⟨356, false, (1153/2000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [46, 28, 14, 23, 78, 68, 67], ⟨237, true, (54561/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,8, true⟩, [44, 10, 63, 38, 39, 36, 47], ⟨68, false, (36301/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,3, true⟩, [45, 11, 64, 39, 45], ⟨236, false, (35777/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,8, true⟩, [46, 12, 65, 40, 71, 43], ⟨268, false, (80993/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,9, false⟩, [47, 13, 66, 41, 68, 9], ⟨469, true, (152571/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,3, true⟩, [48, 62, 15, 4, 48], ⟨237, false, (356501/1000000)⟩⟩]
def state10 : List Endpoint := [⟨237, false, (356501/1000000)⟩, ⟨469, true, (152571/500000)⟩, ⟨268, false, (80993/200000)⟩, ⟨236, false, (35777/100000)⟩, ⟨68, false, (36301/100000)⟩, ⟨237, true, (54561/250000)⟩, ⟨356, false, (1153/2000)⟩, ⟨578, true, (165899/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 2,9, false⟩, [49, 63, 16, 5, 49], ⟨279, false, (88349/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [50, 64, 17, 6, 68, 41], ⟨789, true, (68653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 39, 44, 21, 19, 63, 61], ⟨569, true, (154777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [50, 4, 71, 22, 15, 76], ⟨236, true, (243567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 5, 72, 23, 76, 39], ⟨126, true, (110923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 6, 73, 24, 79, 71, 45], ⟨368, true, (104473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [53, 7, 74, 25, 55, 17], ⟨369, false, (403439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [54, 8, 75, 26, 53, 17], ⟨689, false, (479977/1000000)⟩⟩]
def state11 : List Endpoint := [⟨689, false, (479977/1000000)⟩, ⟨369, false, (403439/1000000)⟩, ⟨368, true, (104473/1000000)⟩, ⟨126, true, (110923/1000000)⟩, ⟨236, true, (243567/1000000)⟩, ⟨569, true, (154777/1000000)⟩, ⟨789, true, (68653/500000)⟩, ⟨279, false, (88349/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 36, 24, 79, 82, 74, 48], ⟨378, true, (48357/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [8, 41, 77, 36, 91, 30, 85], ⟨16, true, (34417/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [16, 40, 35, 41, 94, 93, 91], ⟨27, true, (31317/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [4, 43, 74, 36, 77, 25, 21], ⟨478, true, (32631/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [4, 10, 44, 69, 8, 86, 85], ⟨237, true, (252521/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [5, 11, 45, 70, 5], ⟨789, false, (277773/1000000)⟩⟩, ⟨.polynomial 73, [89, 39], ⟨39, true, (139973/200000)⟩⟩, ⟨.polynomial 0, [42, 40], ⟨239, true, (708149/1000000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (708149/1000000)⟩, ⟨39, true, (139973/200000)⟩, ⟨789, false, (277773/1000000)⟩, ⟨237, true, (252521/1000000)⟩, ⟨478, true, (32631/200000)⟩, ⟨27, true, (31317/250000)⟩, ⟨16, true, (34417/250000)⟩, ⟨378, true, (48357/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [65, 41], ⟨267, false, (36531/250000)⟩⟩, ⟨.polynomial 0, [66, 44], ⟨367, false, (28971/200000)⟩⟩, ⟨.polynomial 74, [78, 50], ⟨249, true, (354527/500000)⟩⟩, ⟨.polynomial 75, [46, 76], ⟨289, true, (350567/500000)⟩⟩, ⟨.polynomial 76, [9, 99, 91], ⟨24, true, (77817/250000)⟩⟩, ⟨.polynomial 77, [60, 11, 86], ⟨13, true, (428267/1000000)⟩⟩, ⟨.polynomial 78, [18, 17, 87], ⟨123, true, (44749/100000)⟩⟩, ⟨.polynomial 2, [72, 10, 86], ⟨279, false, (101867/250000)⟩⟩]
def state13 : List Endpoint := [⟨279, false, (101867/250000)⟩, ⟨123, true, (44749/100000)⟩, ⟨13, true, (428267/1000000)⟩, ⟨24, true, (77817/250000)⟩, ⟨289, true, (350567/500000)⟩, ⟨249, true, (354527/500000)⟩, ⟨367, false, (28971/200000)⟩, ⟨267, false, (36531/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [93, 92, 21], ⟨259, true, (340777/1000000)⟩⟩, ⟨.polynomial 80, [20, 52, 83], ⟨127, true, (305207/1000000)⟩⟩, ⟨.polynomial 81, [90, 89, 34], ⟨139, true, (178733/500000)⟩⟩, ⟨.polynomial 82, [87, 15, 84], ⟨468, true, (69831/200000)⟩⟩, ⟨.polynomial 83, [58, 35, 85], ⟨568, true, (74591/200000)⟩⟩, ⟨.polynomial 84, [86, 61, 27], ⟨689, true, (33951/100000)⟩⟩, ⟨.polynomial 5, [114, 107, 113, 71, 86], ⟨28, true, (1634/15625)⟩⟩, ⟨.polynomial 85, [115, 66, 113, 15, 81], ⟨29, true, (14477/125000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (14477/125000)⟩, ⟨28, true, (1634/15625)⟩, ⟨689, true, (33951/100000)⟩, ⟨568, true, (74591/200000)⟩, ⟨468, true, (69831/200000)⟩, ⟨139, true, (178733/500000)⟩, ⟨127, true, (305207/1000000)⟩, ⟨259, true, (340777/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨29, true, (14477/125000)⟩, ⟨28, true, (1634/15625)⟩, ⟨689, true, (33951/100000)⟩, ⟨568, true, (74591/200000)⟩, ⟨468, true, (69831/200000)⟩, ⟨139, true, (178733/500000)⟩, ⟨127, true, (305207/1000000)⟩, ⟨259, true, (340777/1000000)⟩, ⟨279, false, (101867/250000)⟩, ⟨123, true, (44749/100000)⟩, ⟨13, true, (428267/1000000)⟩, ⟨24, true, (77817/250000)⟩, ⟨289, true, (350567/500000)⟩, ⟨249, true, (354527/500000)⟩, ⟨367, false, (28971/200000)⟩, ⟨267, false, (36531/250000)⟩, ⟨239, true, (708149/1000000)⟩, ⟨39, true, (139973/200000)⟩, ⟨789, false, (277773/1000000)⟩, ⟨237, true, (252521/1000000)⟩, ⟨27, true, (31317/250000)⟩, ⟨378, true, (48357/500000)⟩, ⟨689, false, (479977/1000000)⟩, ⟨369, false, (403439/1000000)⟩, ⟨368, true, (104473/1000000)⟩, ⟨126, true, (110923/1000000)⟩, ⟨236, true, (243567/1000000)⟩, ⟨237, false, (356501/1000000)⟩, ⟨268, false, (80993/200000)⟩, ⟨236, false, (35777/100000)⟩, ⟨68, false, (36301/100000)⟩, ⟨169, true, (2933/25000)⟩, ⟨489, true, (152997/1000000)⟩, ⟨349, true, (43073/200000)⟩, ⟨369, true, (302219/1000000)⟩, ⟨279, true, (4742/15625)⟩, ⟨469, false, (496211/1000000)⟩, ⟨246, true, (71821/250000)⟩, ⟨57, true, (37507/125000)⟩, ⟨278, true, (22863/100000)⟩, ⟨367, true, (20003/200000)⟩, ⟨248, true, (3241/15625)⟩, ⟨267, true, (25321/250000)⟩, ⟨389, true, (64003/500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 32, 34, 35, 36, 41, 42, 43, 47, 48, 50, 51, 54, 55, 57, 58, 59, 72, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 100, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 86, [26, 41, 64, 37, 28], ⟨234, true, (19073/100000)⟩⟩, ⟨.polynomial 9, [0, 63, 17, 38, 47], ⟨236, true, (252343/1000000)⟩⟩, ⟨.polynomial 10, [66, 15, 18, 43, 47], ⟨234, true, (121409/500000)⟩⟩, ⟨.polynomial 87, [77, 46, 20, 67, 51], ⟨38, true, (12781/125000)⟩⟩, ⟨.polynomial 14, [68, 37, 20, 65, 53], ⟨389, true, (130133/1000000)⟩⟩, ⟨.polynomial 88, [14, 26, 69, 65, 32], ⟨138, true, (72829/500000)⟩⟩, ⟨.polynomial 17, [77, 46, 71, 4, 21], ⟨36, true, (3504/15625)⟩⟩, ⟨.polynomial 89, [78, 41, 0, 69, 36], ⟨69, true, (136853/1000000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (136853/1000000)⟩, ⟨36, true, (3504/15625)⟩, ⟨138, true, (72829/500000)⟩, ⟨389, true, (130133/1000000)⟩, ⟨38, true, (12781/125000)⟩, ⟨234, true, (121409/500000)⟩, ⟨236, true, (252343/1000000)⟩, ⟨234, true, (19073/100000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 90, [76, 62, 73, 11, 38], ⟨567, true, (119373/1000000)⟩⟩, ⟨.polynomial 91, [7, 65, 46, 49, 24], ⟨346, true, (71447/200000)⟩⟩, ⟨.polynomial 92, [47, 44, 72, 0, 39], ⟨469, true, (167769/500000)⟩⟩, ⟨.polynomial 20, [48, 66, 36, 67, 26], ⟨146, true, (253437/1000000)⟩⟩, ⟨.polynomial 93, [49, 43, 74, 0, 48], ⟨126, true, (57711/500000)⟩⟩, ⟨.polynomial 94, [50, 15, 75, 17, 49], ⟨268, true, (261999/1000000)⟩⟩, ⟨.polynomial 21, [34, 54, 79, 33, 29], ⟨37, true, (49291/200000)⟩⟩, ⟨.polynomial 95, [35, 69, 80, 54, 30], ⟨78, true, (56309/250000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (56309/250000)⟩, ⟨37, true, (49291/200000)⟩, ⟨268, true, (261999/1000000)⟩, ⟨126, true, (57711/500000)⟩, ⟨146, true, (253437/1000000)⟩, ⟨469, true, (167769/500000)⟩, ⟨346, true, (71447/200000)⟩, ⟨567, true, (119373/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [35, 72, 79, 56, 31], ⟨347, true, (22437/100000)⟩⟩, ⟨.polynomial 26, [36, 71, 59, 38, 31], ⟨278, true, (229747/1000000)⟩⟩, ⟨.polynomial 96, [0, 77, 53, 39, 45], ⟨789, true, (71133/500000)⟩⟩, ⟨.polynomial 97, [82, 74, 25, 75, 34], ⟨147, true, (253437/1000000)⟩⟩, ⟨.polynomial 98, [3, 74, 41, 76, 34], ⟨478, true, (103071/500000)⟩⟩, ⟨.polynomial 29, [17, 79, 88, 82, 72], ⟨358, true, (49171/500000)⟩⟩, ⟨.polynomial 31, [22, 27, 88, 38, 74], ⟨129, true, (12779/100000)⟩⟩, ⟨.polynomial 33, [39, 80, 30, 56, 69], ⟨359, true, (15887/100000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (15887/100000)⟩, ⟨129, true, (12779/100000)⟩, ⟨358, true, (49171/500000)⟩, ⟨478, true, (103071/500000)⟩, ⟨147, true, (253437/1000000)⟩, ⟨789, true, (71133/500000)⟩, ⟨278, true, (229747/1000000)⟩, ⟨347, true, (22437/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [31, 56, 36, 81, 70], ⟨589, true, (66939/500000)⟩⟩, ⟨.polynomial 40, [23, 94, 65, 36, 44, 95, 40], ⟨34, true, (267183/500000)⟩⟩, ⟨.polynomial 41, [60, 37, 88, 0, 42, 96, 55], ⟨49, true, (585921/1000000)⟩⟩, ⟨.polynomial 42, [81, 0, 8, 97, 29, 96, 78], ⟨679, true, (131869/1000000)⟩⟩, ⟨.polynomial 43, [62, 48, 90, 13, 44, 93, 57], ⟨79, true, (8849/25000)⟩⟩, ⟨.polynomial 99, [69, 29, 94, 45, 14, 91, 37], ⟨36, true, (49261/200000)⟩⟩, ⟨.polynomial 100, [95, 42, 84, 30, 14, 92, 38], ⟨68, true, (237867/1000000)⟩⟩, ⟨.polynomial 101, [42, 91, 94, 41, 100, 40, 75], ⟨27, true, (31487/250000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (31487/250000)⟩, ⟨68, true, (237867/1000000)⟩, ⟨36, true, (49261/200000)⟩, ⟨79, true, (8849/25000)⟩, ⟨679, true, (131869/1000000)⟩, ⟨49, true, (585921/1000000)⟩, ⟨34, true, (267183/500000)⟩, ⟨589, true, (66939/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨27, true, (31487/250000)⟩, ⟨68, true, (237867/1000000)⟩, ⟨36, true, (49261/200000)⟩, ⟨79, true, (8849/25000)⟩, ⟨679, true, (131869/1000000)⟩, ⟨589, true, (66939/500000)⟩, ⟨359, true, (15887/100000)⟩, ⟨129, true, (12779/100000)⟩, ⟨358, true, (49171/500000)⟩, ⟨478, true, (103071/500000)⟩, ⟨147, true, (253437/1000000)⟩, ⟨789, true, (71133/500000)⟩, ⟨347, true, (22437/100000)⟩, ⟨78, true, (56309/250000)⟩, ⟨268, true, (261999/1000000)⟩, ⟨126, true, (57711/500000)⟩, ⟨469, true, (167769/500000)⟩, ⟨567, true, (119373/1000000)⟩, ⟨69, true, (136853/1000000)⟩, ⟨138, true, (72829/500000)⟩, ⟨389, true, (130133/1000000)⟩, ⟨38, true, (12781/125000)⟩, ⟨234, true, (121409/500000)⟩, ⟨29, true, (14477/125000)⟩, ⟨28, true, (1634/15625)⟩, ⟨367, false, (28971/200000)⟩, ⟨239, true, (708149/1000000)⟩, ⟨39, true, (139973/200000)⟩, ⟨789, false, (277773/1000000)⟩, ⟨689, false, (479977/1000000)⟩, ⟨369, false, (403439/1000000)⟩, ⟨368, true, (104473/1000000)⟩, ⟨236, false, (35777/100000)⟩, ⟨369, true, (302219/1000000)⟩, ⟨279, true, (4742/15625)⟩, ⟨57, true, (37507/125000)⟩, ⟨367, true, (20003/200000)⟩, ⟨267, true, (25321/250000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 23, 24, 26, 27, 28, 29, 32, 33, 46, 48, 49, 50, 54, 55, 56, 61, 66, 67, 70, 72, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 91, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [35, 20, 13, 6, 55, 49, 44], ⟨578, true, (41513/250000)⟩⟩, ⟨.polynomial 49, [55, 21, 47, 28, 2, 50, 31], ⟨78, true, (123081/500000)⟩⟩, ⟨.polynomial 102, [39, 22, 48, 28, 16, 51, 32], ⟨278, true, (128153/500000)⟩⟩, ⟨.polynomial 50, [36, 55, 54, 15, 29, 51, 35], ⟨479, true, (160481/500000)⟩⟩, ⟨.polynomial 51, [65, 8, 30, 58, 27, 40, 48], ⟨267, true, (26719/250000)⟩⟩, ⟨.polynomial 52, [27, 51, 55, 0, 58, 53, 30], ⟨248, true, (142109/500000)⟩⟩, ⟨.polynomial 53, [59, 10, 26, 1, 32, 52, 44], ⟨367, true, (104997/1000000)⟩⟩, ⟨.polynomial 54, [56, 8, 10, 38, 34, 53, 36], ⟨37, true, (129369/500000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (129369/500000)⟩, ⟨367, true, (104997/1000000)⟩, ⟨248, true, (142109/500000)⟩, ⟨267, true, (26719/250000)⟩, ⟨479, true, (160481/500000)⟩, ⟨278, true, (128153/500000)⟩, ⟨78, true, (123081/500000)⟩, ⟨578, true, (41513/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [58, 42, 2, 57, 61, 4, 36], ⟨234, true, (304227/1000000)⟩⟩, ⟨.polynomial 104, [9, 66, 61], ⟨24, true, (77987/250000)⟩⟩, ⟨.polynomial 105, [2, 13, 59], ⟨39, true, (352849/500000)⟩⟩, ⟨.polynomial 56, [67, 65, 28], ⟨57, true, (305373/1000000)⟩⟩, ⟨.polynomial 106, [0, 10, 11], ⟨58, true, (717587/1000000)⟩⟩, ⟨.polynomial 58, [67, 31, 17], ⟨79, true, (180861/500000)⟩⟩, ⟨.polynomial 107, [12, 0, 57], ⟨789, false, (268611/1000000)⟩⟩, ⟨.polynomial 60, [67, 10, 63], ⟨246, true, (73219/250000)⟩⟩]
def state20 : List Endpoint := [⟨246, true, (73219/250000)⟩, ⟨789, false, (268611/1000000)⟩, ⟨79, true, (180861/500000)⟩, ⟨58, true, (717587/1000000)⟩, ⟨57, true, (305373/1000000)⟩, ⟨39, true, (352849/500000)⟩, ⟨24, true, (77987/250000)⟩, ⟨234, true, (304227/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [0, 67, 32], ⟨249, true, (360707/500000)⟩⟩, ⟨.polynomial 61, [1, 56, 68], ⟨469, false, (490619/1000000)⟩⟩, ⟨.polynomial 108, [33, 13, 65], ⟨127, true, (157649/500000)⟩⟩, ⟨.polynomial 63, [14, 70, 23], ⟨279, true, (66349/200000)⟩⟩, ⟨.polynomial 109, [17, 0, 31], ⟨289, true, (730317/1000000)⟩⟩, ⟨.polynomial 110, [33, 14, 69], ⟨346, true, (422367/1000000)⟩⟩, ⟨.polynomial 111, [0, 52, 38], ⟨349, true, (177233/500000)⟩⟩, ⟨.polynomial 67, [16, 72, 27], ⟨369, true, (164933/500000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (164933/500000)⟩, ⟨349, true, (177233/500000)⟩, ⟨346, true, (422367/1000000)⟩, ⟨289, true, (730317/1000000)⟩, ⟨279, true, (66349/200000)⟩, ⟨127, true, (157649/500000)⟩, ⟨469, false, (490619/1000000)⟩, ⟨249, true, (360707/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 112, [33, 20, 9], ⟨489, true, (258493/1000000)⟩⟩, ⟨.polynomial 113, [71, 29, 36], ⟨689, true, (73427/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [70, 75, 12, 18, 13, 34, 31], ⟨578, true, (17791/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [70, 1, 45, 28, 88, 80, 53], ⟨236, true, (259941/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [71, 39, 14, 26, 89, 81, 54], ⟨237, true, (265763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,3, true⟩, [70, 5, 80, 1, 90, 73], ⟨36, false, (65447/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,8, true⟩, [71, 6, 81, 2, 54, 51, 73], ⟨68, false, (325829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,9, true⟩, [72, 7, 82, 3, 54, 20], ⟨69, true, (27579/200000)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (27579/200000)⟩, ⟨68, false, (325829/1000000)⟩, ⟨36, false, (65447/200000)⟩, ⟨237, true, (265763/1000000)⟩, ⟨236, true, (259941/1000000)⟩, ⟨578, true, (17791/100000)⟩, ⟨689, true, (73427/200000)⟩, ⟨489, true, (258493/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨69, true, (27579/200000)⟩, ⟨68, false, (325829/1000000)⟩, ⟨36, false, (65447/200000)⟩, ⟨237, true, (265763/1000000)⟩, ⟨236, true, (259941/1000000)⟩, ⟨578, true, (17791/100000)⟩, ⟨489, true, (258493/1000000)⟩, ⟨369, true, (164933/500000)⟩, ⟨349, true, (177233/500000)⟩, ⟨346, true, (422367/1000000)⟩, ⟨289, true, (730317/1000000)⟩, ⟨279, true, (66349/200000)⟩, ⟨127, true, (157649/500000)⟩, ⟨469, false, (490619/1000000)⟩, ⟨249, true, (360707/500000)⟩, ⟨246, true, (73219/250000)⟩, ⟨79, true, (180861/500000)⟩, ⟨57, true, (305373/1000000)⟩, ⟨39, true, (352849/500000)⟩, ⟨24, true, (77987/250000)⟩, ⟨234, true, (304227/1000000)⟩, ⟨367, true, (104997/1000000)⟩, ⟨267, true, (26719/250000)⟩, ⟨479, true, (160481/500000)⟩, ⟨78, true, (123081/500000)⟩, ⟨36, true, (49261/200000)⟩, ⟨679, true, (131869/1000000)⟩, ⟨129, true, (12779/100000)⟩, ⟨147, true, (253437/1000000)⟩, ⟨347, true, (22437/100000)⟩, ⟨138, true, (72829/500000)⟩, ⟨389, true, (130133/1000000)⟩, ⟨38, true, (12781/125000)⟩, ⟨29, true, (14477/125000)⟩, ⟨28, true, (1634/15625)⟩, ⟨239, true, (708149/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 27, 28, 30, 34, 36, 39, 42, 44, 51, 52, 53, 55, 56, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 2,3, true⟩, [39, 7, 48, 4, 39], ⟨236, false, (330123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,9, false⟩, [40, 8, 49, 5, 15, 9], ⟨469, true, (359813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [41, 48, 13, 5, 36, 34, 43], ⟨78, false, (324119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,3, true⟩, [42, 49, 14, 6, 42], ⟨237, false, (82061/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [43, 50, 15, 7, 14, 35], ⟨789, true, (36883/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [43, 33, 17, 54, 55, 52, 35], ⟨378, true, (98587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [43, 4, 54, 21, 26, 41], ⟨236, true, (33613/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,7, true⟩, [44, 5, 55, 22, 3, 36, 53], ⟨367, false, (128853/1000000)⟩⟩]
def state23 : List Endpoint := [⟨367, false, (128853/1000000)⟩, ⟨236, true, (33613/125000)⟩, ⟨378, true, (98587/1000000)⟩, ⟨789, true, (36883/250000)⟩, ⟨237, false, (82061/250000)⟩, ⟨78, false, (324119/1000000)⟩, ⟨469, true, (359813/1000000)⟩, ⟨236, false, (330123/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [45, 6, 56, 23, 47, 16], ⟨369, false, (95969/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [46, 7, 57, 24, 45, 15], ⟨689, false, (463191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, false⟩, [47, 33, 21, 59, 29, 43], ⟨27, true, (65179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [48, 34, 22, 60, 48], ⟨479, false, (1807/4000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,6, false⟩, [3, 38, 58, 33, 11, 60], ⟨267, false, (67207/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 6,9, false⟩, [4, 39, 59, 34, 4], ⟨679, false, (185879/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [4, 9, 40, 58, 39, 46, 32], ⟨37, true, (269293/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [5, 10, 41, 59, 8, 65, 50], ⟨237, true, (272537/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (272537/1000000)⟩, ⟨37, true, (269293/1000000)⟩, ⟨679, false, (185879/1000000)⟩, ⟨267, false, (67207/500000)⟩, ⟨479, false, (1807/4000)⟩, ⟨27, true, (65179/500000)⟩, ⟨689, false, (463191/1000000)⟩, ⟨369, false, (95969/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [38, 37], ⟨239, true, (718723/1000000)⟩⟩, ⟨.polynomial 76, [6, 69, 66], ⟨24, true, (158179/500000)⟩⟩, ⟨.polynomial 114, [3, 34, 64], ⟨39, true, (144803/200000)⟩⟩, ⟨.polynomial 115, [36, 43, 24], ⟨58, true, (145889/200000)⟩⟩, ⟨.polynomial 116, [71, 20, 46], ⟨79, true, (90691/250000)⟩⟩, ⟨.polynomial 2, [60, 5, 67], ⟨279, false, (96863/250000)⟩⟩, ⟨.polynomial 117, [71, 33, 45], ⟨249, true, (745707/1000000)⟩⟩, ⟨.polynomial 84, [67, 49, 18], ⟨689, true, (372401/1000000)⟩⟩]
def state25 : List Endpoint := [⟨689, true, (372401/1000000)⟩, ⟨249, true, (745707/1000000)⟩, ⟨279, false, (96863/250000)⟩, ⟨79, true, (90691/250000)⟩, ⟨58, true, (145889/200000)⟩, ⟨39, true, (144803/200000)⟩, ⟨24, true, (158179/500000)⟩, ⟨239, true, (718723/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨689, true, (372401/1000000)⟩, ⟨249, true, (745707/1000000)⟩, ⟨279, false, (96863/250000)⟩, ⟨79, true, (90691/250000)⟩, ⟨58, true, (145889/200000)⟩, ⟨39, true, (144803/200000)⟩, ⟨24, true, (158179/500000)⟩, ⟨239, true, (718723/1000000)⟩, ⟨237, true, (272537/1000000)⟩, ⟨679, false, (185879/1000000)⟩, ⟨267, false, (67207/500000)⟩, ⟨479, false, (1807/4000)⟩, ⟨689, false, (463191/1000000)⟩, ⟨367, false, (128853/1000000)⟩, ⟨378, true, (98587/1000000)⟩, ⟨237, false, (82061/250000)⟩, ⟨78, false, (324119/1000000)⟩, ⟨236, false, (330123/1000000)⟩, ⟨68, false, (325829/1000000)⟩, ⟨36, false, (65447/200000)⟩, ⟨369, true, (164933/500000)⟩, ⟨349, true, (177233/500000)⟩, ⟨346, true, (422367/1000000)⟩, ⟨279, true, (66349/200000)⟩, ⟨469, false, (490619/1000000)⟩, ⟨246, true, (73219/250000)⟩, ⟨234, true, (304227/1000000)⟩, ⟨367, true, (104997/1000000)⟩, ⟨129, true, (12779/100000)⟩, ⟨38, true, (12781/125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 20, 21, 23, 25, 26, 31, 32, 33, 35, 37, 39, 44, 45, 51, 56, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [47, 4, 46, 29, 34], ⟨28, true, (13743/125000)⟩⟩, ⟨.polynomial 118, [7, 29, 46, 2, 32], ⟨29, true, (62623/500000)⟩⟩, ⟨.polynomial 7, [8, 25, 0, 42, 32], ⟨27, true, (133027/1000000)⟩⟩, ⟨.polynomial 9, [29, 42, 10, 28, 33], ⟨236, true, (272437/1000000)⟩⟩, ⟨.polynomial 14, [45, 25, 11, 42, 36], ⟨389, true, (18903/125000)⟩⟩, ⟨.polynomial 119, [1, 19, 46, 32, 20], ⟨368, true, (111573/1000000)⟩⟩, ⟨.polynomial 17, [50, 33, 48, 2, 16], ⟨36, true, (261143/1000000)⟩⟩, ⟨.polynomial 17, [51, 34, 49, 3, 26], ⟨267, true, (53633/500000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (53633/500000)⟩, ⟨36, true, (261143/1000000)⟩, ⟨368, true, (111573/1000000)⟩, ⟨389, true, (18903/125000)⟩, ⟨236, true, (272437/1000000)⟩, ⟨27, true, (133027/1000000)⟩, ⟨29, true, (62623/500000)⟩, ⟨28, true, (13743/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 89, [52, 28, 1, 47, 25], ⟨69, true, (33299/200000)⟩⟩, ⟨.polynomial 120, [2, 44, 51, 3, 27], ⟨367, true, (53191/500000)⟩⟩, ⟨.polynomial 121, [52, 10, 1, 45, 28], ⟨679, true, (76907/500000)⟩⟩, ⟨.polynomial 92, [36, 31, 50, 33, 35], ⟨236, true, (17311/62500)⟩⟩, ⟨.polynomial 122, [0, 47, 4, 6, 25], ⟨268, true, (292789/1000000)⟩⟩, ⟨.polynomial 123, [38, 48, 0, 49, 23], ⟨468, true, (405217/1000000)⟩⟩, ⟨.polynomial 94, [39, 14, 53, 0, 38], ⟨268, true, (299117/1000000)⟩⟩, ⟨.polynomial 21, [12, 5, 57, 23, 25], ⟨37, true, (5877/20000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (5877/20000)⟩, ⟨268, true, (299117/1000000)⟩, ⟨468, true, (405217/1000000)⟩, ⟨268, true, (292789/1000000)⟩, ⟨236, true, (17311/62500)⟩, ⟨679, true, (76907/500000)⟩, ⟨367, true, (53191/500000)⟩, ⟨69, true, (33299/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (5877/20000)⟩, ⟨268, true, (299117/1000000)⟩, ⟨679, true, (76907/500000)⟩, ⟨36, true, (261143/1000000)⟩, ⟨389, true, (18903/125000)⟩, ⟨29, true, (62623/500000)⟩, ⟨28, true, (13743/125000)⟩, ⟨279, false, (96863/250000)⟩, ⟨79, true, (90691/250000)⟩, ⟨39, true, (144803/200000)⟩, ⟨239, true, (718723/1000000)⟩, ⟨679, false, (185879/1000000)⟩, ⟨267, false, (67207/500000)⟩, ⟨479, false, (1807/4000)⟩, ⟨689, false, (463191/1000000)⟩, ⟨367, false, (128853/1000000)⟩, ⟨378, true, (98587/1000000)⟩, ⟨78, false, (324119/1000000)⟩, ⟨236, false, (330123/1000000)⟩, ⟨279, true, (66349/200000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 5, 9, 11, 14, 15, 18, 19, 21, 23, 25, 26, 27, 28, 29, 30, 32, 33, 39, 49, 51, 53, 55, 56, 57, 58, 59, 60] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 124, [27, 19, 8, 24, 13], ⟨27, true, (5719/40000)⟩⟩, ⟨.polynomial 95, [18, 13, 0, 22, 27], ⟨278, false, (325479/1000000)⟩⟩, ⟨.polynomial 125, [1, 4, 28, 21, 14], ⟨79, true, (196571/500000)⟩⟩, ⟨.polynomial 23, [3, 24, 29, 19, 18], ⟨78, true, (141621/500000)⟩⟩, ⟨.polynomial 23, [21, 19, 30, 20, 25], ⟨37, false, (175243/500000)⟩⟩, ⟨.polynomial 126, [1, 27, 2, 21, 0], ⟨789, true, (92871/500000)⟩⟩, ⟨.polynomial 127, [32, 0, 3, 27, 17], ⟨78, true, (28963/100000)⟩⟩, ⟨.polynomial 127, [33, 1, 4, 28, 24], ⟨679, true, (1661/10000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (1661/10000)⟩, ⟨78, true, (28963/100000)⟩, ⟨789, true, (92871/500000)⟩, ⟨37, false, (175243/500000)⟩, ⟨78, true, (141621/500000)⟩, ⟨79, true, (196571/500000)⟩, ⟨278, false, (325479/1000000)⟩, ⟨27, true, (5719/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 128, [24, 0, 30, 29, 23], ⟨789, true, (6069/31250)⟩⟩, ⟨.polynomial 129, [15, 25, 2, 34, 7], ⟨38, true, (58029/500000)⟩⟩, ⟨.polynomial 130, [35, 31, 11, 26, 8], ⟨368, true, (4687/40000)⟩⟩, ⟨.polynomial 131, [21, 3, 34, 33, 18], ⟨369, true, (165219/500000)⟩⟩, ⟨.polynomial 39, [33, 21, 3, 15, 4, 2, 26], ⟨37, true, (296479/1000000)⟩⟩, ⟨.polynomial 43, [1, 12, 36, 0, 23, 39, 31], ⟨79, true, (429107/1000000)⟩⟩, ⟨.polynomial 132, [39, 0, 18, 13, 24, 7, 9], ⟨289, true, (769479/1000000)⟩⟩, ⟨.polynomial 100, [41, 0, 36, 20, 8, 38, 22], ⟨68, true, (7107/25000)⟩⟩]
def state29 : List Endpoint := [⟨68, true, (7107/25000)⟩, ⟨289, true, (769479/1000000)⟩, ⟨79, true, (429107/1000000)⟩, ⟨37, true, (296479/1000000)⟩, ⟨369, true, (165219/500000)⟩, ⟨368, true, (4687/40000)⟩, ⟨38, true, (58029/500000)⟩, ⟨789, true, (6069/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 133, [15, 20, 9, 26, 22, 38, 14], ⟨39, true, (184351/250000)⟩⟩, ⟨.polynomial 54, [39, 1, 3, 6, 0, 38, 31], ⟨37, true, (313687/1000000)⟩⟩, ⟨.polynomial 134, [46, 9, 41, 11, 23, 39, 16], ⟨69, true, (34807/200000)⟩⟩, ⟨.polynomial 105, [1, 39, 41], ⟨79, false, (432643/1000000)⟩⟩, ⟨.polynomial 58, [1, 0, 12], ⟨67, false, (23127/250000)⟩⟩]
def state30 : List Endpoint := [⟨67, false, (23127/250000)⟩, ⟨79, false, (432643/1000000)⟩, ⟨69, true, (34807/200000)⟩, ⟨37, true, (313687/1000000)⟩, ⟨39, true, (184351/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 47) (u := 0) (low := (93/1000)) (high := (23127/250000))
    hstate30 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmppm
