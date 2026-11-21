module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRmpppp

/-! The scalar contradiction of the HA/CR route Rmppppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppmp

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((84784821/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((94571847930853/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((19385464585037/276100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((106921001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((31090875198077/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((222412791/2761000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,7,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8117339985037/276100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,1) false) :: (Bracket.fact (7,8,2) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (118085579001/250000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (35878239/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((35878239/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (13159530989/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((13159530989/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (85072805087/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((85072805087/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (118085579001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-118085579001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(1,[124, 278]), (-1,[247, 128]), (-1,[248, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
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
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (1,[578, 24]), (-1,[78, 245]), (-1,[58, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 5 0 2 7 8
def clause : Clause := [[(-1,[27, 458]), (-1,[278, 45]), (-1,[78, 245]), (1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(-1,[124, 678]), (-1,[148, 267]), (1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(1,[128, 679]), (-1,[189, 267]), (-1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(-1,[345, 678]), (-1,[458, 367]), (1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,9)]), (-1,[(8,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [[(-1,[136, 189]), (-1,[138, 169]), (1,[139, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(1,[37, 178]), (-1,[17, 378]), (-1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [[(1,[36, 128]), (-1,[368, 12]), (-1,[68, 123]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(-1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (1,[168, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 8 2 4 1 7
def clause : Clause := [[(-1,[124, 78]), (1,[147, 28]), (-1,[127, 48]), (-1,[247, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (1,[789, 246]), (-1,[689, 247]), (-1,[679, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨2,4,7,8,9⟩
def clause : Clause := [[(-1,[247, 289]), (-1,[248, 279]), (1,[249, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (-1,[468, 29]), (1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (-1,[158, 367]), (1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(1,[48, 178]), (-1,[18, 478]), (-1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 1 6 7 8
def clause : Clause := [[(-1,[167, 248]), (-1,[678, 124]), (1,[178, 246]), (-1,[168, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(1,[47, 578]), (-1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 6 2 5 1 8
def clause : Clause := [[(-1,[125, 368]), (-1,[158, 236]), (1,[128, 356]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (1,[268, 347]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (-1,[247, 16]), (-1,[47, 126]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (-1,[267, 478]), (1,[278, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,1,6,8⟩
def clause : Clause := [[(-1,[127, 678]), (1,[267, 178]), (-1,[278, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 8) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 28], ⟨467, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [5, 56, 51], ⟨168, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [6, 56, 50], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [84, 78, 83, 79, 20], ⟨36, true, (3181/31250)⟩⟩, ⟨.polynomial 4, [67, 53, 66, 56, 11], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [66, 58, 65, 59, 13], ⟨278, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [86, 48, 84, 52, 28], ⟨358, true, (93817/1000000)⟩⟩, ⟨.polynomial 7, [48, 43, 0, 47, 8], ⟨356, true, (189513/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (189513/1000000)⟩, ⟨358, true, (93817/1000000)⟩, ⟨278, true, (103239/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (3181/31250)⟩, ⟨178, false, (46733/100000)⟩, ⟨168, false, (46733/100000)⟩, ⟨467, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 42, 68, 43, 17], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 9, [69, 42, 68, 43, 18], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 10, [94, 42, 80, 73, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [90, 40, 81, 52, 25], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 12, [65, 41, 1, 42, 18], ⟨189, true, (3179/31250)⟩⟩, ⟨.polynomial 13, [8, 49, 63, 53, 11], ⟨236, true, (29289/250000)⟩⟩, ⟨.polynomial 14, [85, 8, 81, 68, 11], ⟨27, true, (29289/250000)⟩⟩, ⟨.polynomial 15, [93, 49, 88, 57, 17], ⟨48, true, (19549/200000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (19549/200000)⟩, ⟨27, true, (29289/250000)⟩, ⟨236, true, (29289/250000)⟩, ⟨189, true, (3179/31250)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (22037/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 7, 69, 58, 17], ⟨248, true, (10839/100000)⟩⟩, ⟨.polynomial 17, [76, 46, 6, 50, 22], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 18, [9, 101, 71, 94, 1, 90, 26], ⟨68, true, (24207/250000)⟩⟩, ⟨.polynomial 19, [82, 86, 10, 4, 2, 90, 23], ⟨47, true, (64153/500000)⟩⟩, ⟨.polynomial 20, [94, 3, 87, 84, 93, 81, 46], ⟨578, true, (23807/200000)⟩⟩, ⟨.polynomial 21, [100, 15, 60, 103, 92, 86, 25], ⟨37, true, (19229/200000)⟩⟩, ⟨.polynomial 22, [67, 71, 62, 81, 66, 11, 32], ⟨146, true, (175753/1000000)⟩⟩, ⟨.polynomial 23, [64, 72, 63, 79, 15, 12, 33], ⟨156, true, (56473/500000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (56473/500000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨37, true, (19229/200000)⟩, ⟨578, true, (23807/200000)⟩, ⟨47, true, (64153/500000)⟩, ⟨68, true, (24207/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨248, true, (10839/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [64, 71, 60, 13, 62, 73, 34], ⟨168, true, (39047/250000)⟩⟩, ⟨.polynomial 25, [102, 65, 100, 70, 101, 66, 45], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 26, [101, 65, 95, 67, 100, 66, 46], ⟨567, true, (14257/125000)⟩⟩, ⟨.polynomial 27, [89, 15, 76, 72, 86, 67, 38], ⟨469, true, (25263/125000)⟩⟩, ⟨.polynomial 28, [86, 16, 77, 69, 84, 68, 39], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 29, [79, 17, 76, 69, 78, 67, 40], ⟨689, true, (89891/500000)⟩⟩, ⟨.polynomial 30, [15, 64, 24, 107, 97, 94, 53], ⟨457, true, (116711/1000000)⟩⟩, ⟨.polynomial 31, [22, 89, 84, 5, 14, 7, 39], ⟨568, true, (77197/500000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (77197/500000)⟩, ⟨457, true, (116711/1000000)⟩, ⟨689, true, (89891/500000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (14257/125000)⟩, ⟨456, true, (40647/250000)⟩, ⟨168, true, (39047/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [95, 59, 23, 83, 15, 60, 36], ⟨467, true, (20223/200000)⟩⟩, ⟨.polynomial 33, [20, 84, 80, 61, 22, 60, 37], ⟨679, true, (49469/500000)⟩⟩, ⟨.polynomial 34, [80, 61, 68, 71, 76, 7, 33], ⟨358, true, (889/8000)⟩⟩, ⟨.polynomial 35, [20, 102, 29], ⟨28, true, (62679/200000)⟩⟩, ⟨.polynomial 36, [14, 16, 79], ⟨34, true, (317451/1000000)⟩⟩, ⟨.polynomial 37, [113, 112, 11], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 38, [114, 110, 15], ⟨14, true, (361753/1000000)⟩⟩, ⟨.polynomial 39, [115, 107, 11], ⟨49, true, (48513/125000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (48513/125000)⟩, ⟨14, true, (361753/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (317451/1000000)⟩, ⟨28, true, (62679/200000)⟩, ⟨358, true, (889/8000)⟩, ⟨679, true, (49469/500000)⟩, ⟨467, true, (20223/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [115, 109, 13], ⟨57, true, (37507/125000)⟩⟩, ⟨.polynomial 41, [116, 22, 9], ⟨58, true, (172111/500000)⟩⟩, ⟨.polynomial 42, [114, 23, 17], ⟨18, true, (10813/31250)⟩⟩, ⟨.polynomial 43, [24, 111, 13], ⟨89, true, (36961/100000)⟩⟩, ⟨.polynomial 44, [30, 39, 84], ⟨123, true, (62679/200000)⟩⟩, ⟨.polynomial 45, [106, 102, 14], ⟨245, true, (302711/1000000)⟩⟩, ⟨.polynomial 46, [107, 97, 13], ⟨246, true, (57423/200000)⟩⟩, ⟨.polynomial 47, [54, 96, 19], ⟨246, false, (581391/1000000)⟩⟩]
def state5 : List Endpoint := [⟨246, false, (581391/1000000)⟩, ⟨246, true, (57423/200000)⟩, ⟨245, true, (302711/1000000)⟩, ⟨123, true, (62679/200000)⟩, ⟨89, true, (36961/100000)⟩, ⟨18, true, (10813/31250)⟩, ⟨58, true, (172111/500000)⟩, ⟨57, true, (37507/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨246, false, (581391/1000000)⟩, ⟨246, true, (57423/200000)⟩, ⟨245, true, (302711/1000000)⟩, ⟨123, true, (62679/200000)⟩, ⟨89, true, (36961/100000)⟩, ⟨18, true, (10813/31250)⟩, ⟨58, true, (172111/500000)⟩, ⟨57, true, (37507/125000)⟩, ⟨49, true, (48513/125000)⟩, ⟨14, true, (361753/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (317451/1000000)⟩, ⟨28, true, (62679/200000)⟩, ⟨358, true, (889/8000)⟩, ⟨679, true, (49469/500000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨456, true, (40647/250000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨37, true, (19229/200000)⟩, ⟨578, true, (23807/200000)⟩, ⟨47, true, (64153/500000)⟩, ⟨68, true, (24207/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨248, true, (10839/100000)⟩, ⟨48, true, (19549/200000)⟩, ⟨27, true, (29289/250000)⟩, ⟨189, true, (3179/31250)⟩, ⟨129, true, (243/2500)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨356, true, (189513/1000000)⟩, ⟨278, true, (103239/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (3181/31250)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (118085579001/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 94, 95, 97, 99, 101, 105, 106, 107, 109, 111, 113, 114, 115, 117, 118, 119, 120, 123, 124, 128, 131, 132, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [79, 75, 15], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 49, [34, 77, 60], ⟨127, true, (289239/1000000)⟩⟩, ⟨.polynomial 50, [78, 34, 60], ⟨268, true, (289239/1000000)⟩⟩, ⟨.polynomial 51, [79, 78, 17], ⟨279, true, (142469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [60, 83, 94, 97, 29, 28, 68], ⟨468, true, (95713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [59, 37, 90, 31, 60, 50], ⟨17, false, (561939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [60, 38, 91, 32, 100, 45], ⟨127, false, (21177/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [61, 39, 92, 33, 17, 9, 71], ⟨457, true, (87293/500000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (87293/500000)⟩, ⟨127, false, (21177/40000)⟩, ⟨17, false, (561939/1000000)⟩, ⟨468, true, (95713/1000000)⟩, ⟨279, true, (142469/500000)⟩, ⟨268, true, (289239/1000000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨259, true, (37647/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [62, 40, 93, 34, 17, 90, 38], ⟨147, true, (252889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [63, 41, 94, 35, 100, 10, 4], ⟨467, true, (6283/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [64, 42, 95, 36, 18, 90, 39], ⟨479, true, (255049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [65, 43, 96, 37, 16, 88], ⟨178, true, (89129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [66, 44, 97, 38, 16, 86], ⟨789, true, (182589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [66, 44, 103, 47, 64, 50], ⟨368, false, (253177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 83, 103, 48, 20, 27, 75], ⟨568, true, (79951/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [64, 32, 105, 106, 26, 107], ⟨36, true, (2129/20000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (2129/20000)⟩, ⟨568, true, (79951/500000)⟩, ⟨368, false, (253177/500000)⟩, ⟨789, true, (182589/1000000)⟩, ⟨178, true, (89129/500000)⟩, ⟨479, true, (255049/1000000)⟩, ⟨467, true, (6283/50000)⟩, ⟨147, true, (252889/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [64, 34, 105, 107, 101, 78, 4], ⟨678, true, (10353/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 2, 39, 107, 104, 77, 44], ⟨169, true, (46963/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [12, 77, 104, 107, 113, 21, 102], ⟨236, true, (5179/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [13, 78, 105, 108, 29, 84, 11], ⟨456, true, (16921/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [14, 79, 106, 109, 26, 81, 40], ⟨568, true, (172089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [64, 12, 19, 102, 78, 30], ⟨47, false, (87677/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [65, 13, 20, 103, 46, 99], ⟨278, true, (27351/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [66, 14, 21, 104, 65, 51], ⟨279, false, (130073/250000)⟩⟩]
def state8 : List Endpoint := [⟨279, false, (130073/250000)⟩, ⟨278, true, (27351/250000)⟩, ⟨47, false, (87677/250000)⟩, ⟨568, true, (172089/1000000)⟩, ⟨456, true, (16921/100000)⟩, ⟨236, true, (5179/40000)⟩, ⟨169, true, (46963/500000)⟩, ⟨678, true, (10353/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [67, 15, 22, 105, 23, 87, 84], ⟨579, true, (153063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [25, 15, 101, 106, 108, 96, 91], ⟨378, true, (1918/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [68, 42, 101, 27, 108, 54], ⟨126, true, (26369/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [69, 43, 102, 28, 66, 57, 54], ⟨168, false, (215159/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,8, false⟩, [70, 17, 24, 109, 67, 58, 55], ⟨178, false, (430803/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [22, 88, 105, 2, 109, 52, 18], ⟨469, true, (233807/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [23, 89, 106, 3, 29, 90, 5], ⟨569, true, (70767/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [24, 90, 107, 4, 108, 19], ⟨168, true, (157423/1000000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (157423/1000000)⟩, ⟨569, true, (70767/500000)⟩, ⟨469, true, (233807/1000000)⟩, ⟨178, false, (430803/1000000)⟩, ⟨168, false, (215159/500000)⟩, ⟨126, true, (26369/250000)⟩, ⟨378, true, (1918/15625)⟩, ⟨579, true, (153063/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨168, true, (157423/1000000)⟩, ⟨569, true, (70767/500000)⟩, ⟨469, true, (233807/1000000)⟩, ⟨178, false, (430803/1000000)⟩, ⟨168, false, (215159/500000)⟩, ⟨126, true, (26369/250000)⟩, ⟨378, true, (1918/15625)⟩, ⟨279, false, (130073/250000)⟩, ⟨278, true, (27351/250000)⟩, ⟨47, false, (87677/250000)⟩, ⟨568, true, (172089/1000000)⟩, ⟨456, true, (16921/100000)⟩, ⟨236, true, (5179/40000)⟩, ⟨169, true, (46963/500000)⟩, ⟨678, true, (10353/100000)⟩, ⟨36, true, (2129/20000)⟩, ⟨368, false, (253177/500000)⟩, ⟨789, true, (182589/1000000)⟩, ⟨178, true, (89129/500000)⟩, ⟨467, true, (6283/50000)⟩, ⟨147, true, (252889/1000000)⟩, ⟨457, true, (87293/500000)⟩, ⟨127, false, (21177/40000)⟩, ⟨268, true, (289239/1000000)⟩, ⟨57, true, (37507/125000)⟩, ⟨28, true, (62679/200000)⟩, ⟨358, true, (889/8000)⟩, ⟨679, true, (49469/500000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨37, true, (19229/200000)⟩, ⟨47, true, (64153/500000)⟩, ⟨68, true, (24207/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨248, true, (10839/100000)⟩, ⟨189, true, (3179/31250)⟩, ⟨129, true, (243/2500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 29, 39, 44, 45, 46, 50, 51, 53, 54, 55, 56, 59, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 122, 123, 125, 126, 127] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [22, 57, 73, 5, 71, 34, 17], ⟨689, true, (221877/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [8, 28, 73, 74, 87, 83, 82], ⟨16, true, (63123/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [41, 1, 74, 25, 76, 37], ⟨126, true, (6607/62500)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [19, 17, 9, 67, 90, 88, 28], ⟨27, true, (133479/1000000)⟩⟩, ⟨.polynomial 0, [23, 61], ⟨124, true, (72551/100000)⟩⟩, ⟨.polynomial 52, [24, 32], ⟨249, true, (91431/125000)⟩⟩, ⟨.polynomial 53, [63, 20], ⟨128, true, (35169/50000)⟩⟩, ⟨.polynomial 54, [21, 34], ⟨289, true, (354659/500000)⟩⟩]
def state10 : List Endpoint := [⟨289, true, (354659/500000)⟩, ⟨128, true, (35169/50000)⟩, ⟨249, true, (91431/125000)⟩, ⟨124, true, (72551/100000)⟩, ⟨27, true, (133479/1000000)⟩, ⟨126, true, (6607/62500)⟩, ⟨16, true, (63123/500000)⟩, ⟨689, true, (221877/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [4, 38, 85], ⟨24, true, (70957/200000)⟩⟩, ⟨.polynomial 56, [24, 7, 75], ⟨13, true, (5089/15625)⟩⟩, ⟨.polynomial 57, [39, 89, 16], ⟨38, true, (311897/1000000)⟩⟩, ⟨.polynomial 58, [95, 94, 22], ⟨45, true, (35521/100000)⟩⟩, ⟨.polynomial 59, [96, 10, 40], ⟨14, true, (394999/1000000)⟩⟩, ⟨.polynomial 60, [96, 44, 23], ⟨58, true, (361917/1000000)⟩⟩, ⟨.polynomial 61, [12, 94, 71], ⟨17, true, (156123/500000)⟩⟩, ⟨.polynomial 62, [13, 46, 15], ⟨18, true, (380497/1000000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (380497/1000000)⟩, ⟨17, true, (156123/500000)⟩, ⟨58, true, (361917/1000000)⟩, ⟨14, true, (394999/1000000)⟩, ⟨45, true, (35521/100000)⟩, ⟨38, true, (311897/1000000)⟩, ⟨13, true, (5089/15625)⟩, ⟨24, true, (70957/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [28, 13, 82], ⟨123, true, (328187/1000000)⟩⟩, ⟨.polynomial 64, [94, 92, 38], ⟨245, true, (180293/500000)⟩⟩, ⟨.polynomial 65, [95, 91, 37], ⟨246, true, (15583/50000)⟩⟩, ⟨.polynomial 66, [62, 91, 21], ⟨246, false, (68711/125000)⟩⟩, ⟨.polynomial 67, [96, 92, 21], ⟨259, true, (163767/500000)⟩⟩, ⟨.polynomial 68, [18, 94, 78], ⟨127, true, (4558/15625)⟩⟩, ⟨.polynomial 69, [95, 30, 36], ⟨268, true, (152967/500000)⟩⟩, ⟨.polynomial 70, [92, 88, 43], ⟨134, true, (438889/1000000)⟩⟩]
def state12 : List Endpoint := [⟨134, true, (438889/1000000)⟩, ⟨268, true, (152967/500000)⟩, ⟨127, true, (4558/15625)⟩, ⟨259, true, (163767/500000)⟩, ⟨246, false, (68711/125000)⟩, ⟨246, true, (15583/50000)⟩, ⟨245, true, (180293/500000)⟩, ⟨123, true, (328187/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [89, 30, 42], ⟨138, true, (39401/100000)⟩⟩, ⟨.polynomial 72, [89, 31, 39], ⟨368, true, (159641/500000)⟩⟩, ⟨.polynomial 73, [9, 59, 104, 21, 66], ⟨234, true, (12277/100000)⟩⟩, ⟨.polynomial 4, [22, 99, 8, 62, 70], ⟨126, true, (111541/1000000)⟩⟩, ⟨.polynomial 5, [105, 21, 61, 6, 72], ⟨278, true, (22141/200000)⟩⟩, ⟨.polynomial 7, [96, 3, 55, 95, 66], ⟨356, true, (108691/500000)⟩⟩, ⟨.polynomial 8, [25, 92, 63, 93, 75], ⟨148, true, (117187/1000000)⟩⟩, ⟨.polynomial 9, [64, 92, 25, 93, 76], ⟨489, true, (22639/200000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (22639/200000)⟩, ⟨148, true, (117187/1000000)⟩, ⟨356, true, (108691/500000)⟩, ⟨278, true, (22141/200000)⟩, ⟨126, true, (111541/1000000)⟩, ⟨234, true, (12277/100000)⟩, ⟨368, true, (159641/500000)⟩, ⟨138, true, (39401/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨489, true, (22639/200000)⟩, ⟨148, true, (117187/1000000)⟩, ⟨356, true, (108691/500000)⟩, ⟨278, true, (22141/200000)⟩, ⟨126, true, (111541/1000000)⟩, ⟨234, true, (12277/100000)⟩, ⟨368, true, (159641/500000)⟩, ⟨138, true, (39401/100000)⟩, ⟨134, true, (438889/1000000)⟩, ⟨268, true, (152967/500000)⟩, ⟨127, true, (4558/15625)⟩, ⟨259, true, (163767/500000)⟩, ⟨246, false, (68711/125000)⟩, ⟨245, true, (180293/500000)⟩, ⟨123, true, (328187/1000000)⟩, ⟨18, true, (380497/1000000)⟩, ⟨17, true, (156123/500000)⟩, ⟨58, true, (361917/1000000)⟩, ⟨14, true, (394999/1000000)⟩, ⟨45, true, (35521/100000)⟩, ⟨38, true, (311897/1000000)⟩, ⟨13, true, (5089/15625)⟩, ⟨24, true, (70957/200000)⟩, ⟨289, true, (354659/500000)⟩, ⟨128, true, (35169/50000)⟩, ⟨249, true, (91431/125000)⟩, ⟨124, true, (72551/100000)⟩, ⟨16, true, (63123/500000)⟩, ⟨689, true, (221877/1000000)⟩, ⟨469, true, (233807/1000000)⟩, ⟨178, false, (430803/1000000)⟩, ⟨168, false, (215159/500000)⟩, ⟨378, true, (1918/15625)⟩, ⟨279, false, (130073/250000)⟩, ⟨47, false, (87677/250000)⟩, ⟨169, true, (46963/500000)⟩, ⟨678, true, (10353/100000)⟩, ⟨467, true, (6283/50000)⟩, ⟨147, true, (252889/1000000)⟩, ⟨57, true, (37507/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 34, 35, 36, 38, 39, 41, 45, 46, 51, 52, 56, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [86, 40, 82, 26, 53], ⟨129, true, (4067/40000)⟩⟩, ⟨.polynomial 12, [25, 64, 0, 65, 48], ⟨189, true, (10391/100000)⟩⟩, ⟨.polynomial 74, [73, 0, 9, 37, 33], ⟨139, true, (108457/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 12, 74, 34], ⟨236, true, (74439/500000)⟩⟩, ⟨.polynomial 14, [20, 7, 84, 14, 34], ⟨27, true, (35803/250000)⟩⟩, ⟨.polynomial 75, [21, 37, 85, 75, 35], ⟨37, true, (109047/1000000)⟩⟩, ⟨.polynomial 15, [26, 73, 23, 79, 49], ⟨48, true, (7377/62500)⟩⟩, ⟨.polynomial 76, [86, 7, 30, 80, 48], ⟨248, true, (5543/50000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (5543/50000)⟩, ⟨48, true, (7377/62500)⟩, ⟨37, true, (109047/1000000)⟩, ⟨27, true, (35803/250000)⟩, ⟨236, true, (74439/500000)⟩, ⟨139, true, (108457/1000000)⟩, ⟨189, true, (10391/100000)⟩, ⟨129, true, (4067/40000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [33, 71, 7, 74, 54], ⟨149, true, (102897/1000000)⟩⟩, ⟨.polynomial 18, [10, 94, 33, 93, 1, 36, 58], ⟨68, true, (103033/1000000)⟩⟩, ⟨.polynomial 19, [36, 90, 11, 5, 2, 26, 55], ⟨47, true, (1133/8000)⟩⟩, ⟨.polynomial 77, [85, 91, 78, 5, 84, 50, 45], ⟨358, true, (35309/250000)⟩⟩, ⟨.polynomial 78, [33, 90, 82, 34, 28, 17, 61], ⟨37, true, (57969/500000)⟩⟩, ⟨.polynomial 20, [52, 5, 93, 26, 30, 91, 74], ⟨578, true, (145589/1000000)⟩⟩, ⟨.polynomial 79, [30, 6, 94, 40, 29, 92, 75], ⟨178, true, (99619/500000)⟩⟩, ⟨.polynomial 80, [21, 101, 5, 29, 35, 19, 60], ⟨36, true, (117113/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (117113/1000000)⟩, ⟨178, true, (99619/500000)⟩, ⟨578, true, (145589/1000000)⟩, ⟨37, true, (57969/500000)⟩, ⟨358, true, (35309/250000)⟩, ⟨47, true, (1133/8000)⟩, ⟨68, true, (103033/1000000)⟩, ⟨149, true, (102897/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [78, 41, 53, 15, 54, 91, 49], ⟨146, true, (100251/500000)⟩⟩, ⟨.polynomial 82, [79, 40, 53, 16, 2, 92, 50], ⟨168, true, (22829/125000)⟩⟩, ⟨.polynomial 25, [37, 89, 101, 26, 102, 90, 74], ⟨456, true, (86767/500000)⟩⟩, ⟨.polynomial 26, [102, 89, 100, 91, 58, 90, 75], ⟨567, true, (117023/1000000)⟩⟩, ⟨.polynomial 83, [56, 34, 23, 91, 29, 90, 62], ⟨267, true, (52699/500000)⟩⟩, ⟨.polynomial 84, [19, 17, 44, 92, 20, 27, 66], ⟨369, true, (67851/500000)⟩⟩, ⟨.polynomial 85, [36, 87, 29, 100, 101, 60, 67], ⟨347, true, (54021/500000)⟩⟩, ⟨.polynomial 86, [14, 2, 22, 60, 48, 85, 72], ⟨679, true, (1307/12500)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (1307/12500)⟩, ⟨347, true, (54021/500000)⟩, ⟨369, true, (67851/500000)⟩, ⟨267, true, (52699/500000)⟩, ⟨567, true, (117023/1000000)⟩, ⟨456, true, (86767/500000)⟩, ⟨168, true, (22829/125000)⟩, ⟨146, true, (100251/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [46, 59, 42, 99, 110, 53, 73], ⟨69, true, (52369/500000)⟩⟩, ⟨.polynomial 88, [20, 14, 103], ⟨24, true, (377837/1000000)⟩⟩, ⟨.polynomial 37, [110, 109, 7], ⟨45, true, (179767/500000)⟩⟩, ⟨.polynomial 38, [111, 54, 10], ⟨14, true, (104937/250000)⟩⟩, ⟨.polynomial 39, [112, 3, 57], ⟨49, true, (86309/200000)⟩⟩, ⟨.polynomial 40, [112, 110, 9], ⟨57, true, (303023/1000000)⟩⟩, ⟨.polynomial 43, [20, 5, 58], ⟨89, true, (26853/62500)⟩⟩, ⟨.polynomial 89, [27, 106, 9], ⟨239, true, (18879/50000)⟩⟩]
def state17 : List Endpoint := [⟨239, true, (18879/50000)⟩, ⟨89, true, (26853/62500)⟩, ⟨57, true, (303023/1000000)⟩, ⟨49, true, (86309/200000)⟩, ⟨14, true, (104937/250000)⟩, ⟨45, true, (179767/500000)⟩, ⟨24, true, (377837/1000000)⟩, ⟨69, true, (52369/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [110, 11, 69], ⟨246, true, (162029/500000)⟩⟩, ⟨.polynomial 90, [109, 36, 19], ⟨258, true, (174647/500000)⟩⟩, ⟨.polynomial 49, [38, 13, 96], ⟨127, true, (309939/1000000)⟩⟩, ⟨.polynomial 51, [14, 110, 11], ⟨279, true, (151479/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [96, 113, 119, 121, 29, 28, 103], ⟨468, true, (98781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [95, 40, 117, 32, 10, 50, 104], ⟨457, true, (189703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [96, 41, 118, 33, 10, 64, 39], ⟨147, true, (277319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [97, 42, 119, 34, 123, 6, 2], ⟨467, true, (5307/40000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (5307/40000)⟩, ⟨147, true, (277319/1000000)⟩, ⟨457, true, (189703/1000000)⟩, ⟨468, true, (98781/1000000)⟩, ⟨279, true, (151479/500000)⟩, ⟨127, true, (309939/1000000)⟩, ⟨258, true, (174647/500000)⟩, ⟨246, true, (162029/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨467, true, (5307/40000)⟩, ⟨147, true, (277319/1000000)⟩, ⟨457, true, (189703/1000000)⟩, ⟨279, true, (151479/500000)⟩, ⟨127, true, (309939/1000000)⟩, ⟨258, true, (174647/500000)⟩, ⟨246, true, (162029/500000)⟩, ⟨239, true, (18879/50000)⟩, ⟨89, true, (26853/62500)⟩, ⟨57, true, (303023/1000000)⟩, ⟨49, true, (86309/200000)⟩, ⟨14, true, (104937/250000)⟩, ⟨24, true, (377837/1000000)⟩, ⟨679, true, (1307/12500)⟩, ⟨347, true, (54021/500000)⟩, ⟨267, true, (52699/500000)⟩, ⟨168, true, (22829/125000)⟩, ⟨146, true, (100251/500000)⟩, ⟨36, true, (117113/1000000)⟩, ⟨178, true, (99619/500000)⟩, ⟨578, true, (145589/1000000)⟩, ⟨37, true, (57969/500000)⟩, ⟨358, true, (35309/250000)⟩, ⟨47, true, (1133/8000)⟩, ⟨68, true, (103033/1000000)⟩, ⟨149, true, (102897/1000000)⟩, ⟨248, true, (5543/50000)⟩, ⟨27, true, (35803/250000)⟩, ⟨139, true, (108457/1000000)⟩, ⟨189, true, (10391/100000)⟩, ⟨129, true, (4067/40000)⟩, ⟨489, true, (22639/200000)⟩, ⟨148, true, (117187/1000000)⟩, ⟨356, true, (108691/500000)⟩, ⟨278, true, (22141/200000)⟩, ⟨234, true, (12277/100000)⟩, ⟨368, true, (159641/500000)⟩, ⟨259, true, (163767/500000)⟩, ⟨246, false, (68711/125000)⟩, ⟨245, true, (180293/500000)⟩, ⟨17, true, (156123/500000)⟩, ⟨289, true, (354659/500000)⟩, ⟨128, true, (35169/50000)⟩, ⟨249, true, (91431/125000)⟩, ⟨124, true, (72551/100000)⟩, ⟨16, true, (63123/500000)⟩, ⟨469, true, (233807/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 51, 52, 53, 56, 63, 64, 65, 66, 67, 69, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [63, 34, 84, 27, 10, 43, 31], ⟨479, true, (278077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 8,9, false⟩, [64, 35, 85, 28, 9, 42], ⟨789, true, (40369/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 35, 89, 20, 88, 30, 69], ⟨169, true, (1183/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [61, 20, 48, 91, 87, 72, 22], ⟨678, true, (106121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [58, 5, 8, 86, 16, 94], ⟨27, true, (5739/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [59, 6, 9, 87, 70, 16], ⟨47, false, (328259/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [60, 7, 10, 88, 60], ⟨127, false, (7909/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [61, 8, 11, 89, 33, 49], ⟨278, true, (113833/1000000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (113833/1000000)⟩, ⟨127, false, (7909/15625)⟩, ⟨47, false, (328259/1000000)⟩, ⟨27, true, (5739/40000)⟩, ⟨678, true, (106121/1000000)⟩, ⟨169, true, (1183/12500)⟩, ⟨789, true, (40369/200000)⟩, ⟨479, true, (278077/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [62, 9, 12, 90, 61, 38], ⟨279, false, (495387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 10, 13, 91, 46, 79, 76], ⟨579, true, (33441/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [48, 10, 25, 92, 93, 87, 46], ⟨378, true, (131283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [64, 57, 90, 17, 46, 18], ⟨236, true, (1221/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [65, 58, 91, 18, 56, 42], ⟨126, true, (114571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [66, 59, 92, 19, 67, 38], ⟨146, false, (421393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [67, 60, 93, 20, 65, 46, 43], ⟨168, false, (24319/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [68, 14, 18, 97, 69, 40], ⟨147, false, (469619/1000000)⟩⟩]
def state20 : List Endpoint := [⟨147, false, (469619/1000000)⟩, ⟨168, false, (24319/62500)⟩, ⟨146, false, (421393/1000000)⟩, ⟨126, true, (114571/1000000)⟩, ⟨236, true, (1221/8000)⟩, ⟨378, true, (131283/1000000)⟩, ⟨579, true, (33441/200000)⟩, ⟨279, false, (495387/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,8, false⟩, [69, 15, 19, 98, 67, 48, 45], ⟨178, false, (40863/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [10, 83, 32, 4, 56, 89, 19], ⟨456, true, (5689/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [11, 84, 33, 5, 44, 50, 87], ⟨468, true, (101317/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [12, 85, 34, 6, 62, 44, 18], ⟨469, true, (16127/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [13, 86, 35, 7, 25, 88, 40], ⟨568, true, (49337/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [14, 87, 36, 8, 58, 88, 11], ⟨569, true, (152887/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [15, 88, 37, 9, 63, 51, 20], ⟨689, true, (237309/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [14, 36, 102, 38, 113, 63, 109], ⟨16, true, (134159/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (134159/1000000)⟩, ⟨689, true, (237309/1000000)⟩, ⟨569, true, (152887/1000000)⟩, ⟨568, true, (49337/250000)⟩, ⟨469, true, (16127/62500)⟩, ⟨468, true, (101317/1000000)⟩, ⟨456, true, (5689/31250)⟩, ⟨178, false, (40863/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, true, (134159/1000000)⟩, ⟨689, true, (237309/1000000)⟩, ⟨569, true, (152887/1000000)⟩, ⟨568, true, (49337/250000)⟩, ⟨469, true, (16127/62500)⟩, ⟨468, true, (101317/1000000)⟩, ⟨456, true, (5689/31250)⟩, ⟨178, false, (40863/100000)⟩, ⟨147, false, (469619/1000000)⟩, ⟨168, false, (24319/62500)⟩, ⟨146, false, (421393/1000000)⟩, ⟨126, true, (114571/1000000)⟩, ⟨236, true, (1221/8000)⟩, ⟨378, true, (131283/1000000)⟩, ⟨279, false, (495387/1000000)⟩, ⟨278, true, (113833/1000000)⟩, ⟨47, false, (328259/1000000)⟩, ⟨27, true, (5739/40000)⟩, ⟨678, true, (106121/1000000)⟩, ⟨169, true, (1183/12500)⟩, ⟨467, true, (5307/40000)⟩, ⟨147, true, (277319/1000000)⟩, ⟨457, true, (189703/1000000)⟩, ⟨57, true, (303023/1000000)⟩, ⟨679, true, (1307/12500)⟩, ⟨347, true, (54021/500000)⟩, ⟨267, true, (52699/500000)⟩, ⟨168, true, (22829/125000)⟩, ⟨146, true, (100251/500000)⟩, ⟨178, true, (99619/500000)⟩, ⟨37, true, (57969/500000)⟩, ⟨358, true, (35309/250000)⟩, ⟨47, true, (1133/8000)⟩, ⟨68, true, (103033/1000000)⟩, ⟨149, true, (102897/1000000)⟩, ⟨248, true, (5543/50000)⟩, ⟨129, true, (4067/40000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 24, 25, 26, 33, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 49, 50, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 0, [20, 56], ⟨124, true, (29301/40000)⟩⟩, ⟨.polynomial 52, [21, 25], ⟨249, true, (148817/200000)⟩⟩, ⟨.polynomial 53, [58, 20], ⟨128, true, (705971/1000000)⟩⟩, ⟨.polynomial 54, [21, 27], ⟨289, true, (717531/1000000)⟩⟩, ⟨.polynomial 55, [21, 36, 76], ⟨24, true, (3781/10000)⟩⟩, ⟨.polynomial 57, [35, 79, 18], ⟨38, true, (340221/1000000)⟩⟩, ⟨.polynomial 58, [84, 83, 12], ⟨45, true, (23003/62500)⟩⟩, ⟨.polynomial 59, [85, 7, 35], ⟨14, true, (427661/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (427661/1000000)⟩, ⟨45, true, (23003/62500)⟩, ⟨38, true, (340221/1000000)⟩, ⟨24, true, (3781/10000)⟩, ⟨289, true, (717531/1000000)⟩, ⟨128, true, (705971/1000000)⟩, ⟨249, true, (148817/200000)⟩, ⟨124, true, (29301/40000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [85, 41, 11], ⟨58, true, (393381/1000000)⟩⟩, ⟨.polynomial 61, [9, 84, 65], ⟨17, true, (320159/1000000)⟩⟩, ⟨.polynomial 62, [10, 43, 37], ⟨18, true, (26239/62500)⟩⟩, ⟨.polynomial 63, [23, 22, 76], ⟨123, true, (90049/250000)⟩⟩, ⟨.polynomial 64, [84, 82, 34], ⟨245, true, (375703/1000000)⟩⟩, ⟨.polynomial 65, [85, 39, 33], ⟨246, true, (331073/1000000)⟩⟩, ⟨.polynomial 66, [57, 83, 18], ⟨246, false, (525463/1000000)⟩⟩, ⟨.polynomial 67, [86, 84, 17], ⟨259, true, (338887/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (338887/1000000)⟩, ⟨246, false, (525463/1000000)⟩, ⟨246, true, (331073/1000000)⟩, ⟨245, true, (375703/1000000)⟩, ⟨123, true, (90049/250000)⟩, ⟨18, true, (26239/62500)⟩, ⟨17, true, (320159/1000000)⟩, ⟨58, true, (393381/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [27, 42, 72], ⟨127, true, (312969/1000000)⟩⟩, ⟨.polynomial 69, [43, 32, 35], ⟨268, true, (40669/125000)⟩⟩, ⟨.polynomial 70, [43, 82, 39], ⟨134, true, (478361/1000000)⟩⟩, ⟨.polynomial 71, [83, 32, 48], ⟨138, true, (423521/1000000)⟩⟩, ⟨.polynomial 72, [83, 33, 38], ⟨368, true, (82601/250000)⟩⟩, ⟨.polynomial 4, [20, 90, 7, 57, 64], ⟨126, true, (116129/1000000)⟩⟩, ⟨.polynomial 5, [94, 19, 57, 5, 66], ⟨278, true, (114491/1000000)⟩⟩, ⟨.polynomial 7, [89, 2, 54, 88, 61], ⟨356, true, (228491/1000000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (228491/1000000)⟩, ⟨278, true, (114491/1000000)⟩, ⟨126, true, (116129/1000000)⟩, ⟨368, true, (82601/250000)⟩, ⟨138, true, (423521/1000000)⟩, ⟨134, true, (478361/1000000)⟩, ⟨268, true, (40669/125000)⟩, ⟨127, true, (312969/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 8, [23, 85, 59, 86, 69], ⟨148, true, (59287/500000)⟩⟩, ⟨.polynomial 9, [60, 85, 23, 86, 70], ⟨489, true, (115231/1000000)⟩⟩, ⟨.polynomial 10, [106, 60, 102, 25, 74], ⟨129, true, (103181/1000000)⟩⟩, ⟨.polynomial 91, [8, 46, 92, 61, 37], ⟨139, true, (130143/1000000)⟩⟩, ⟨.polynomial 92, [28, 7, 61, 93, 37], ⟨36, true, (27709/200000)⟩⟩, ⟨.polynomial 13, [7, 8, 11, 94, 38], ⟨236, true, (44093/250000)⟩⟩, ⟨.polynomial 14, [20, 7, 104, 13, 37], ⟨27, true, (160931/1000000)⟩⟩, ⟨.polynomial 75, [21, 44, 105, 95, 38], ⟨37, true, (4961/40000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (4961/40000)⟩, ⟨27, true, (160931/1000000)⟩, ⟨236, true, (44093/250000)⟩, ⟨36, true, (27709/200000)⟩, ⟨139, true, (130143/1000000)⟩, ⟨129, true, (103181/1000000)⟩, ⟨489, true, (115231/1000000)⟩, ⟨148, true, (59287/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [26, 93, 23, 99, 71], ⟨48, true, (25701/200000)⟩⟩, ⟨.polynomial 76, [106, 7, 29, 100, 70], ⟨248, true, (112241/1000000)⟩⟩, ⟨.polynomial 17, [32, 91, 7, 94, 76], ⟨149, true, (26161/250000)⟩⟩, ⟨.polynomial 93, [19, 9, 31, 95, 78], ⟨589, true, (60343/500000)⟩⟩, ⟨.polynomial 94, [9, 0, 32, 93, 78], ⟨189, true, (52579/500000)⟩⟩, ⟨.polynomial 18, [12, 116, 34, 115, 3, 37, 81], ⟨68, true, (104667/1000000)⟩⟩, ⟨.polynomial 19, [37, 112, 13, 7, 4, 28, 79], ⟨47, true, (73357/500000)⟩⟩, ⟨.polynomial 77, [107, 113, 100, 7, 106, 62, 55], ⟨358, true, (155979/1000000)⟩⟩]
def state26 : List Endpoint := [⟨358, true, (155979/1000000)⟩, ⟨47, true, (73357/500000)⟩, ⟨68, true, (104667/1000000)⟩, ⟨189, true, (52579/500000)⟩, ⟨589, true, (60343/500000)⟩, ⟨149, true, (26161/250000)⟩, ⟨248, true, (112241/1000000)⟩, ⟨48, true, (25701/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨358, true, (155979/1000000)⟩, ⟨47, true, (73357/500000)⟩, ⟨68, true, (104667/1000000)⟩, ⟨189, true, (52579/500000)⟩, ⟨149, true, (26161/250000)⟩, ⟨248, true, (112241/1000000)⟩, ⟨48, true, (25701/200000)⟩, ⟨37, true, (4961/40000)⟩, ⟨27, true, (160931/1000000)⟩, ⟨236, true, (44093/250000)⟩, ⟨36, true, (27709/200000)⟩, ⟨139, true, (130143/1000000)⟩, ⟨129, true, (103181/1000000)⟩, ⟨489, true, (115231/1000000)⟩, ⟨148, true, (59287/500000)⟩, ⟨356, true, (228491/1000000)⟩, ⟨278, true, (114491/1000000)⟩, ⟨126, true, (116129/1000000)⟩, ⟨368, true, (82601/250000)⟩, ⟨138, true, (423521/1000000)⟩, ⟨268, true, (40669/125000)⟩, ⟨127, true, (312969/1000000)⟩, ⟨259, true, (338887/1000000)⟩, ⟨246, false, (525463/1000000)⟩, ⟨245, true, (375703/1000000)⟩, ⟨123, true, (90049/250000)⟩, ⟨18, true, (26239/62500)⟩, ⟨17, true, (320159/1000000)⟩, ⟨58, true, (393381/1000000)⟩, ⟨14, true, (427661/1000000)⟩, ⟨45, true, (23003/62500)⟩, ⟨24, true, (3781/10000)⟩, ⟨289, true, (717531/1000000)⟩, ⟨249, true, (148817/200000)⟩, ⟨124, true, (29301/40000)⟩, ⟨16, true, (134159/1000000)⟩, ⟨689, true, (237309/1000000)⟩, ⟨469, true, (16127/62500)⟩, ⟨468, true, (101317/1000000)⟩, ⟨147, false, (469619/1000000)⟩, ⟨279, false, (495387/1000000)⟩, ⟨678, true, (106121/1000000)⟩, ⟨169, true, (1183/12500)⟩, ⟨467, true, (5307/40000)⟩, ⟨147, true, (277319/1000000)⟩, ⟨57, true, (303023/1000000)⟩, ⟨679, true, (1307/12500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 44, 45, 48, 54, 58, 59, 60, 61, 63, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 95, [39, 63, 34, 83, 81, 26, 21], ⟨48, false, (50157/100000)⟩⟩, ⟨.polynomial 20, [46, 6, 84, 25, 29, 82, 66], ⟨578, true, (152951/1000000)⟩⟩, ⟨.polynomial 79, [29, 7, 85, 36, 28, 83, 67], ⟨178, true, (51849/250000)⟩⟩, ⟨.polynomial 96, [44, 36, 39, 84, 49, 8, 26], ⟨789, true, (13413/62500)⟩⟩, ⟨.polynomial 81, [70, 37, 47, 16, 48, 82, 44], ⟨146, true, (27423/125000)⟩⟩, ⟨.polynomial 82, [71, 37, 46, 17, 2, 83, 45], ⟨168, true, (195741/1000000)⟩⟩, ⟨.polynomial 26, [92, 80, 90, 82, 51, 81, 67], ⟨567, true, (117441/1000000)⟩⟩, ⟨.polynomial 83, [48, 32, 23, 82, 27, 81, 55], ⟨267, true, (2867/25000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (2867/25000)⟩, ⟨567, true, (117441/1000000)⟩, ⟨168, true, (195741/1000000)⟩, ⟨146, true, (27423/125000)⟩, ⟨789, true, (13413/62500)⟩, ⟨178, true, (51849/250000)⟩, ⟨578, true, (152951/1000000)⟩, ⟨48, false, (50157/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [33, 77, 27, 89, 90, 52, 59], ⟨347, true, (23513/200000)⟩⟩, ⟨.polynomial 86, [13, 1, 21, 52, 42, 75, 63], ⟨679, true, (5413/50000)⟩⟩, ⟨.polynomial 87, [41, 52, 39, 88, 98, 47, 64], ⟨69, true, (5679/50000)⟩⟩, ⟨.polynomial 88, [19, 12, 92], ⟨24, true, (80129/200000)⟩⟩, ⟨.polynomial 36, [19, 13, 3], ⟨34, true, (24269/62500)⟩⟩, ⟨.polynomial 38, [100, 48, 8], ⟨14, true, (446543/1000000)⟩⟩, ⟨.polynomial 39, [101, 3, 51], ⟨49, true, (116153/250000)⟩⟩, ⟨.polynomial 40, [101, 99, 8], ⟨57, true, (303441/1000000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (303441/1000000)⟩, ⟨49, true, (116153/250000)⟩, ⟨14, true, (446543/1000000)⟩, ⟨34, true, (24269/62500)⟩, ⟨24, true, (80129/200000)⟩, ⟨69, true, (5679/50000)⟩, ⟨679, true, (5413/50000)⟩, ⟨347, true, (23513/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [97, 8, 59], ⟨246, true, (68071/200000)⟩⟩, ⟨.polynomial 90, [96, 33, 15], ⟨258, true, (180221/500000)⟩⟩, ⟨.polynomial 49, [35, 10, 84], ⟨127, true, (323809/1000000)⟩⟩, ⟨.polynomial 51, [11, 97, 9], ⟨279, true, (15797/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [83, 36, 103, 28, 84, 76], ⟨17, false, (35/64)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [84, 37, 104, 29, 51, 45, 92], ⟨457, true, (195729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [85, 38, 105, 30, 8, 56, 36], ⟨147, true, (57369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [86, 39, 106, 31, 110, 6, 61], ⟨467, true, (68139/500000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (68139/500000)⟩, ⟨147, true, (57369/200000)⟩, ⟨457, true, (195729/1000000)⟩, ⟨17, false, (35/64)⟩, ⟨279, true, (15797/50000)⟩, ⟨127, true, (323809/1000000)⟩, ⟨258, true, (180221/500000)⟩, ⟨246, true, (68071/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [87, 40, 107, 32, 9, 57, 37], ⟨479, true, (11613/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 40, 111, 35, 110, 36, 92], ⟨169, true, (96941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [84, 21, 61, 113, 109, 95, 23], ⟨678, true, (13391/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,8, true⟩, [6, 93, 111, 62, 33, 41, 96], ⟨468, true, (51693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [82, 5, 9, 109, 93, 14], ⟨47, false, (314497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [83, 6, 10, 110, 83], ⟨127, false, (9933/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [84, 7, 11, 111, 83, 42], ⟨279, false, (242851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [85, 8, 12, 112, 53, 101, 98], ⟨579, true, (173469/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (173469/1000000)⟩, ⟨279, false, (242851/500000)⟩, ⟨127, false, (9933/20000)⟩, ⟨47, false, (314497/1000000)⟩, ⟨468, true, (51693/500000)⟩, ⟨678, true, (13391/125000)⟩, ⟨169, true, (96941/1000000)⟩, ⟨479, true, (11613/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨579, true, (173469/1000000)⟩, ⟨279, false, (242851/500000)⟩, ⟨127, false, (9933/20000)⟩, ⟨47, false, (314497/1000000)⟩, ⟨468, true, (51693/500000)⟩, ⟨678, true, (13391/125000)⟩, ⟨169, true, (96941/1000000)⟩, ⟨479, true, (11613/40000)⟩, ⟨467, true, (68139/500000)⟩, ⟨147, true, (57369/200000)⟩, ⟨457, true, (195729/1000000)⟩, ⟨279, true, (15797/50000)⟩, ⟨258, true, (180221/500000)⟩, ⟨246, true, (68071/200000)⟩, ⟨57, true, (303441/1000000)⟩, ⟨34, true, (24269/62500)⟩, ⟨24, true, (80129/200000)⟩, ⟨679, true, (5413/50000)⟩, ⟨347, true, (23513/200000)⟩, ⟨267, true, (2867/25000)⟩, ⟨168, true, (195741/1000000)⟩, ⟨146, true, (27423/125000)⟩, ⟨789, true, (13413/62500)⟩, ⟨178, true, (51849/250000)⟩, ⟨578, true, (152951/1000000)⟩, ⟨48, false, (50157/100000)⟩, ⟨358, true, (155979/1000000)⟩, ⟨68, true, (104667/1000000)⟩, ⟨189, true, (52579/500000)⟩, ⟨149, true, (26161/250000)⟩, ⟨248, true, (112241/1000000)⟩, ⟨37, true, (4961/40000)⟩, ⟨236, true, (44093/250000)⟩, ⟨129, true, (103181/1000000)⟩, ⟨148, true, (59287/500000)⟩, ⟨368, true, (82601/250000)⟩, ⟨259, true, (338887/1000000)⟩, ⟨246, false, (525463/1000000)⟩, ⟨245, true, (375703/1000000)⟩, ⟨17, true, (320159/1000000)⟩, ⟨289, true, (717531/1000000)⟩, ⟨249, true, (148817/200000)⟩, ⟨124, true, (29301/40000)⟩, ⟨469, true, (16127/62500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 41, 44, 46, 50, 54, 55, 56, 59, 64, 65, 66, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [37, 8, 19, 76, 77, 72, 35], ⟨378, true, (135017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 44, 74, 14, 43, 34], ⟨126, true, (11779/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [52, 45, 75, 15, 53, 31], ⟨146, false, (80501/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [53, 46, 76, 16, 51, 37, 31], ⟨168, false, (185467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [54, 11, 15, 80, 34, 44], ⟨278, true, (116591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [55, 12, 16, 81, 56, 34], ⟨147, false, (456451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,8, false⟩, [56, 13, 17, 82, 54, 40, 34], ⟨178, false, (393831/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [9, 68, 26, 5, 45, 74, 17], ⟨456, true, (9393/50000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (9393/50000)⟩, ⟨178, false, (393831/1000000)⟩, ⟨147, false, (456451/1000000)⟩, ⟨278, true, (116591/1000000)⟩, ⟨168, false, (185467/500000)⟩, ⟨146, false, (80501/200000)⟩, ⟨126, true, (11779/100000)⟩, ⟨378, true, (135017/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [10, 69, 27, 6, 49, 37, 15], ⟨469, true, (13421/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [11, 70, 28, 7, 21, 72, 33], ⟨568, true, (102999/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [12, 71, 29, 8, 46, 72, 10], ⟨569, true, (9883/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [13, 72, 30, 9, 51, 39, 33], ⟨689, true, (49157/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [13, 29, 85, 31, 95, 51, 92], ⟨16, true, (27299/200000)⟩⟩, ⟨.polynomial 0, [21, 74], ⟨124, true, (11502/15625)⟩⟩, ⟨.polynomial 52, [22, 31], ⟨249, true, (187847/250000)⟩⟩, ⟨.polynomial 54, [20, 32], ⟨289, true, (361119/500000)⟩⟩]
def state32 : List Endpoint := [⟨289, true, (361119/500000)⟩, ⟨249, true, (187847/250000)⟩, ⟨124, true, (11502/15625)⟩, ⟨16, true, (27299/200000)⟩, ⟨689, true, (49157/200000)⟩, ⟨569, true, (9883/62500)⟩, ⟨568, true, (102999/500000)⟩, ⟨469, true, (13421/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [47, 94, 15], ⟨38, true, (176021/500000)⟩⟩, ⟨.polynomial 58, [99, 98, 9], ⟨45, true, (18693/50000)⟩⟩, ⟨.polynomial 59, [100, 5, 39], ⟨14, true, (448879/1000000)⟩⟩, ⟨.polynomial 60, [100, 46, 9], ⟨58, true, (80733/200000)⟩⟩, ⟨.polynomial 61, [7, 99, 81], ⟨17, true, (64499/200000)⟩⟩, ⟨.polynomial 62, [8, 48, 41], ⟨18, true, (436903/1000000)⟩⟩, ⟨.polynomial 63, [54, 20, 92], ⟨123, true, (193581/500000)⟩⟩, ⟨.polynomial 64, [99, 97, 33], ⟨245, true, (381729/1000000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (381729/1000000)⟩, ⟨123, true, (193581/500000)⟩, ⟨18, true, (436903/1000000)⟩, ⟨17, true, (64499/200000)⟩, ⟨58, true, (80733/200000)⟩, ⟨14, true, (448879/1000000)⟩, ⟨45, true, (18693/50000)⟩, ⟨38, true, (176021/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [100, 43, 32], ⟨246, true, (171979/500000)⟩⟩, ⟨.polynomial 66, [75, 98, 16], ⟨246, false, (20603/40000)⟩⟩, ⟨.polynomial 66, [76, 1, 99], ⟨469, false, (439537/1000000)⟩⟩, ⟨.polynomial 67, [102, 100, 16], ⟨259, true, (5377/15625)⟩⟩, ⟨.polynomial 68, [26, 47, 89], ⟨127, true, (32547/100000)⟩⟩, ⟨.polynomial 69, [48, 24, 34], ⟨268, true, (338399/1000000)⟩⟩, ⟨.polynomial 70, [48, 99, 39], ⟨134, true, (49741/100000)⟩⟩, ⟨.polynomial 71, [100, 30, 54], ⟨138, true, (435413/1000000)⟩⟩]
def state34 : List Endpoint := [⟨138, true, (435413/1000000)⟩, ⟨134, true, (49741/100000)⟩, ⟨268, true, (338399/1000000)⟩, ⟨127, true, (32547/100000)⟩, ⟨259, true, (5377/15625)⟩, ⟨469, false, (439537/1000000)⟩, ⟨246, false, (20603/40000)⟩, ⟨246, true, (171979/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 72, [100, 31, 37], ⟨368, true, (67029/200000)⟩⟩, ⟨.polynomial 97, [49, 66, 116, 18, 84], ⟨29, true, (126889/1000000)⟩⟩, ⟨.polynomial 4, [20, 107, 9, 67, 84], ⟨126, true, (118597/1000000)⟩⟩, ⟨.polynomial 98, [111, 19, 65, 46, 85], ⟨278, true, (11709/100000)⟩⟩, ⟨.polynomial 7, [107, 3, 62, 106, 81], ⟨356, true, (58371/250000)⟩⟩, ⟨.polynomial 99, [52, 103, 19, 109, 62], ⟨345, true, (70659/500000)⟩⟩, ⟨.polynomial 8, [24, 104, 68, 105, 90], ⟨148, true, (119307/1000000)⟩⟩, ⟨.polynomial 100, [15, 68, 25, 104, 89], ⟨145, true, (773/6250)⟩⟩]
def state35 : List Endpoint := [⟨145, true, (773/6250)⟩, ⟨148, true, (119307/1000000)⟩, ⟨345, true, (70659/500000)⟩, ⟨356, true, (58371/250000)⟩, ⟨278, true, (11709/100000)⟩, ⟨126, true, (118597/1000000)⟩, ⟨29, true, (126889/1000000)⟩, ⟨368, true, (67029/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨145, true, (773/6250)⟩, ⟨148, true, (119307/1000000)⟩, ⟨345, true, (70659/500000)⟩, ⟨356, true, (58371/250000)⟩, ⟨278, true, (11709/100000)⟩, ⟨126, true, (118597/1000000)⟩, ⟨29, true, (126889/1000000)⟩, ⟨368, true, (67029/200000)⟩, ⟨138, true, (435413/1000000)⟩, ⟨134, true, (49741/100000)⟩, ⟨268, true, (338399/1000000)⟩, ⟨127, true, (32547/100000)⟩, ⟨259, true, (5377/15625)⟩, ⟨469, false, (439537/1000000)⟩, ⟨246, false, (20603/40000)⟩, ⟨246, true, (171979/500000)⟩, ⟨245, true, (381729/1000000)⟩, ⟨123, true, (193581/500000)⟩, ⟨18, true, (436903/1000000)⟩, ⟨17, true, (64499/200000)⟩, ⟨58, true, (80733/200000)⟩, ⟨14, true, (448879/1000000)⟩, ⟨45, true, (18693/50000)⟩, ⟨38, true, (176021/500000)⟩, ⟨289, true, (361119/500000)⟩, ⟨249, true, (187847/250000)⟩, ⟨124, true, (11502/15625)⟩, ⟨16, true, (27299/200000)⟩, ⟨689, true, (49157/200000)⟩, ⟨568, true, (102999/500000)⟩, ⟨469, true, (13421/50000)⟩, ⟨178, false, (393831/1000000)⟩, ⟨147, false, (456451/1000000)⟩, ⟨168, false, (185467/500000)⟩, ⟨146, false, (80501/200000)⟩, ⟨378, true, (135017/1000000)⟩, ⟨279, false, (242851/500000)⟩, ⟨47, false, (314497/1000000)⟩, ⟨468, true, (51693/500000)⟩, ⟨678, true, (13391/125000)⟩, ⟨169, true, (96941/1000000)⟩, ⟨467, true, (68139/500000)⟩, ⟨147, true, (57369/200000)⟩, ⟨57, true, (303441/1000000)⟩, ⟨24, true, (80129/200000)⟩, ⟨679, true, (5413/50000)⟩, ⟨146, true, (27423/125000)⟩, ⟨68, true, (104667/1000000)⟩, ⟨149, true, (26161/250000)⟩, ⟨248, true, (112241/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 36, 37, 39, 41, 43, 44, 45, 46, 48, 49, 54, 56, 57, 61, 67, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 9, [49, 71, 25, 72, 58], ⟨489, true, (58201/500000)⟩⟩, ⟨.polynomial 10, [89, 49, 86, 27, 61], ⟨129, true, (51921/500000)⟩⟩, ⟨.polynomial 91, [11, 42, 77, 50, 36], ⟨139, true, (17997/125000)⟩⟩, ⟨.polynomial 92, [30, 10, 50, 78, 36], ⟨36, true, (149567/1000000)⟩⟩, ⟨.polynomial 13, [9, 11, 14, 79, 37], ⟨236, true, (191997/1000000)⟩⟩, ⟨.polynomial 101, [20, 45, 83, 51, 18], ⟨126, true, (122279/1000000)⟩⟩, ⟨.polynomial 14, [25, 10, 89, 17, 37], ⟨27, true, (86369/500000)⟩⟩, ⟨.polynomial 75, [26, 42, 90, 81, 38], ⟨37, true, (66261/500000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (66261/500000)⟩, ⟨27, true, (86369/500000)⟩, ⟨126, true, (122279/1000000)⟩, ⟨236, true, (191997/1000000)⟩, ⟨36, true, (149567/1000000)⟩, ⟨139, true, (17997/125000)⟩, ⟨129, true, (51921/500000)⟩, ⟨489, true, (58201/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [31, 80, 28, 85, 60], ⟨48, true, (132377/1000000)⟩⟩, ⟨.polynomial 76, [91, 8, 33, 86, 59], ⟨248, true, (56517/500000)⟩⟩, ⟨.polynomial 17, [35, 78, 8, 81, 65], ⟨149, true, (105627/1000000)⟩⟩, ⟨.polynomial 93, [23, 10, 35, 82, 67], ⟨589, true, (61167/500000)⟩⟩, ⟨.polynomial 94, [10, 0, 36, 80, 67], ⟨189, true, (13259/125000)⟩⟩, ⟨.polynomial 19, [39, 96, 14, 6, 3, 32, 67], ⟨47, true, (149549/1000000)⟩⟩, ⟨.polynomial 77, [16, 97, 86, 6, 91, 57, 51], ⟨358, true, (170707/1000000)⟩⟩, ⟨.polynomial 95, [47, 80, 41, 98, 96, 33, 26], ⟨48, false, (453639/1000000)⟩⟩]
def state37 : List Endpoint := [⟨48, false, (453639/1000000)⟩, ⟨358, true, (170707/1000000)⟩, ⟨47, true, (149549/1000000)⟩, ⟨189, true, (13259/125000)⟩, ⟨589, true, (61167/500000)⟩, ⟨149, true, (105627/1000000)⟩, ⟨248, true, (56517/500000)⟩, ⟨48, true, (132377/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 79, [35, 6, 99, 42, 34, 97, 82], ⟨178, true, (105467/500000)⟩⟩, ⟨.polynomial 96, [56, 42, 45, 98, 62, 7, 31], ⟨789, true, (224413/1000000)⟩⟩, ⟨.polynomial 102, [105, 42, 56, 24, 9, 96, 74], ⟨68, true, (21129/200000)⟩⟩, ⟨.polynomial 81, [86, 44, 60, 17, 61, 97, 55], ⟨146, true, (56983/250000)⟩⟩, ⟨.polynomial 82, [87, 44, 59, 18, 3, 98, 56], ⟨168, true, (201583/1000000)⟩⟩, ⟨.polynomial 83, [60, 38, 25, 96, 31, 95, 72], ⟨267, true, (121501/1000000)⟩⟩, ⟨.polynomial 85, [39, 92, 30, 103, 104, 64, 76], ⟨347, true, (61463/500000)⟩⟩, ⟨.polynomial 103, [39, 63, 94, 17, 35, 3, 79], ⟨156, true, (36171/250000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (36171/250000)⟩, ⟨347, true, (61463/500000)⟩, ⟨267, true, (121501/1000000)⟩, ⟨168, true, (201583/1000000)⟩, ⟨146, true, (56983/250000)⟩, ⟨68, true, (21129/200000)⟩, ⟨789, true, (224413/1000000)⟩, ⟨178, true, (105467/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 86, [13, 2, 22, 65, 49, 91, 81], ⟨679, true, (110513/1000000)⟩⟩, ⟨.polynomial 104, [101, 64, 94, 98, 10, 92, 76], ⟨567, true, (5991/50000)⟩⟩, ⟨.polynomial 87, [70, 66, 47, 104, 114, 56, 83], ⟨69, true, (6021/50000)⟩⟩, ⟨.polynomial 88, [20, 13, 108], ⟨24, true, (415287/1000000)⟩⟩, ⟨.polynomial 36, [20, 14, 5], ⟨34, true, (404997/1000000)⟩⟩, ⟨.polynomial 38, [116, 56, 9], ⟨14, true, (457427/1000000)⟩⟩, ⟨.polynomial 39, [117, 3, 60], ⟨49, true, (6023/12500)⟩⟩, ⟨.polynomial 40, [117, 115, 5], ⟨57, true, (15291/50000)⟩⟩]
def state39 : List Endpoint := [⟨57, true, (15291/50000)⟩, ⟨49, true, (6023/12500)⟩, ⟨14, true, (457427/1000000)⟩, ⟨34, true, (404997/1000000)⟩, ⟨24, true, (415287/1000000)⟩, ⟨69, true, (6021/50000)⟩, ⟨567, true, (5991/50000)⟩, ⟨679, true, (110513/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨57, true, (15291/50000)⟩, ⟨49, true, (6023/12500)⟩, ⟨14, true, (457427/1000000)⟩, ⟨34, true, (404997/1000000)⟩, ⟨24, true, (415287/1000000)⟩, ⟨679, true, (110513/1000000)⟩, ⟨156, true, (36171/250000)⟩, ⟨347, true, (61463/500000)⟩, ⟨267, true, (121501/1000000)⟩, ⟨168, true, (201583/1000000)⟩, ⟨146, true, (56983/250000)⟩, ⟨68, true, (21129/200000)⟩, ⟨789, true, (224413/1000000)⟩, ⟨178, true, (105467/500000)⟩, ⟨48, false, (453639/1000000)⟩, ⟨358, true, (170707/1000000)⟩, ⟨189, true, (13259/125000)⟩, ⟨149, true, (105627/1000000)⟩, ⟨248, true, (56517/500000)⟩, ⟨48, true, (132377/1000000)⟩, ⟨27, true, (86369/500000)⟩, ⟨126, true, (122279/1000000)⟩, ⟨236, true, (191997/1000000)⟩, ⟨36, true, (149567/1000000)⟩, ⟨139, true, (17997/125000)⟩, ⟨129, true, (51921/500000)⟩, ⟨489, true, (58201/500000)⟩, ⟨145, true, (773/6250)⟩, ⟨148, true, (119307/1000000)⟩, ⟨356, true, (58371/250000)⟩, ⟨278, true, (11709/100000)⟩, ⟨368, true, (67029/200000)⟩, ⟨259, true, (5377/15625)⟩, ⟨246, false, (20603/40000)⟩, ⟨245, true, (381729/1000000)⟩, ⟨17, true, (64499/200000)⟩, ⟨45, true, (18693/50000)⟩, ⟨289, true, (361119/500000)⟩, ⟨249, true, (187847/250000)⟩, ⟨124, true, (11502/15625)⟩, ⟨16, true, (27299/200000)⟩, ⟨568, true, (102999/500000)⟩, ⟨469, true, (13421/50000)⟩, ⟨468, true, (51693/500000)⟩, ⟨467, true, (68139/500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 44, 46, 48, 51, 54, 56, 57, 58, 59, 61, 62, 70, 73, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [81, 11, 41], ⟨58, true, (404643/1000000)⟩⟩, ⟨.polynomial 44, [23, 22, 71], ⟨123, true, (101819/250000)⟩⟩, ⟨.polynomial 46, [78, 10, 46], ⟨246, true, (350779/1000000)⟩⟩, ⟨.polynomial 49, [24, 11, 65], ⟨127, true, (16839/50000)⟩⟩, ⟨.polynomial 51, [12, 77, 9], ⟨279, true, (162507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [65, 35, 83, 25, 41, 39, 72], ⟨457, true, (99603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [66, 36, 84, 26, 8, 45, 34], ⟨147, true, (291681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [67, 37, 85, 27, 89, 4, 50], ⟨467, true, (138811/1000000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (138811/1000000)⟩, ⟨147, true, (291681/1000000)⟩, ⟨457, true, (99603/500000)⟩, ⟨279, true, (162507/500000)⟩, ⟨127, true, (16839/50000)⟩, ⟨246, true, (350779/1000000)⟩, ⟨123, true, (101819/250000)⟩, ⟨58, true, (404643/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [68, 38, 86, 28, 9, 46, 34], ⟨479, true, (297467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [68, 38, 90, 32, 66, 56], ⟨368, false, (504127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 39, 91, 33, 90, 34, 73], ⟨169, true, (12301/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 81, 51, 34, 30, 83, 39], ⟨468, true, (10451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 82, 52, 35, 11, 27, 76], ⟨568, true, (213577/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [68, 23, 53, 95, 91, 78, 26], ⟨678, true, (21513/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [66, 7, 10, 90, 75, 16], ⟨47, false, (303131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 8, 11, 91, 67], ⟨127, false, (245907/500000)⟩⟩]
def state41 : List Endpoint := [⟨127, false, (245907/500000)⟩, ⟨47, false, (303131/1000000)⟩, ⟨678, true, (21513/200000)⟩, ⟨568, true, (213577/1000000)⟩, ⟨468, true, (10451/100000)⟩, ⟨169, true, (12301/125000)⟩, ⟨368, false, (504127/1000000)⟩, ⟨479, true, (297467/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [68, 9, 12, 92, 67, 41], ⟨279, false, (96159/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 10, 13, 93, 49, 83, 80], ⟨579, true, (17657/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [70, 11, 14, 94, 67, 46], ⟨178, false, (381931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [52, 11, 27, 95, 96, 91, 50], ⟨378, true, (1709/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [71, 62, 93, 17, 72, 37], ⟨146, false, (390443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [72, 63, 94, 18, 70, 49, 37], ⟨168, false, (179629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [73, 13, 17, 98, 40, 59], ⟨278, true, (118547/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [7, 85, 31, 44, 57, 50, 17], ⟨456, true, (191253/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (191253/1000000)⟩, ⟨278, true, (118547/1000000)⟩, ⟨168, false, (179629/500000)⟩, ⟨146, false, (390443/1000000)⟩, ⟨378, true, (1709/12500)⟩, ⟨178, false, (381931/1000000)⟩, ⟨579, true, (17657/100000)⟩, ⟨279, false, (96159/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [8, 86, 32, 45, 62, 41, 15], ⟨469, true, (137717/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [9, 87, 33, 46, 57, 88, 7], ⟨569, true, (32253/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [10, 88, 34, 47, 63, 42, 38], ⟨689, true, (252009/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [10, 32, 100, 35, 110, 62, 107], ⟨16, true, (137391/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [18, 14, 8, 96, 52, 17, 44], ⟨179, true, (13693/125000)⟩⟩, ⟨.polynomial 0, [21, 91], ⟨124, true, (738661/1000000)⟩⟩, ⟨.polynomial 52, [22, 35], ⟨249, true, (378087/500000)⟩⟩, ⟨.polynomial 53, [93, 17], ⟨128, true, (141483/200000)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (141483/200000)⟩, ⟨249, true, (378087/500000)⟩, ⟨124, true, (738661/1000000)⟩, ⟨179, true, (13693/125000)⟩, ⟨16, true, (137391/1000000)⟩, ⟨689, true, (252009/1000000)⟩, ⟨569, true, (32253/200000)⟩, ⟨469, true, (137717/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨128, true, (141483/200000)⟩, ⟨249, true, (378087/500000)⟩, ⟨124, true, (738661/1000000)⟩, ⟨179, true, (13693/125000)⟩, ⟨16, true, (137391/1000000)⟩, ⟨689, true, (252009/1000000)⟩, ⟨569, true, (32253/200000)⟩, ⟨469, true, (137717/500000)⟩, ⟨456, true, (191253/1000000)⟩, ⟨278, true, (118547/1000000)⟩, ⟨168, false, (179629/500000)⟩, ⟨146, false, (390443/1000000)⟩, ⟨378, true, (1709/12500)⟩, ⟨178, false, (381931/1000000)⟩, ⟨279, false, (96159/200000)⟩, ⟨127, false, (245907/500000)⟩, ⟨47, false, (303131/1000000)⟩, ⟨678, true, (21513/200000)⟩, ⟨568, true, (213577/1000000)⟩, ⟨468, true, (10451/100000)⟩, ⟨169, true, (12301/125000)⟩, ⟨467, true, (138811/1000000)⟩, ⟨147, true, (291681/1000000)⟩, ⟨457, true, (99603/500000)⟩, ⟨279, true, (162507/500000)⟩, ⟨127, true, (16839/50000)⟩, ⟨123, true, (101819/250000)⟩, ⟨57, true, (15291/50000)⟩, ⟨34, true, (404997/1000000)⟩, ⟨24, true, (415287/1000000)⟩, ⟨679, true, (110513/1000000)⟩, ⟨156, true, (36171/250000)⟩, ⟨347, true, (61463/500000)⟩, ⟨267, true, (121501/1000000)⟩, ⟨168, true, (201583/1000000)⟩, ⟨146, true, (56983/250000)⟩, ⟨68, true, (21129/200000)⟩, ⟨178, true, (105467/500000)⟩, ⟨48, false, (453639/1000000)⟩, ⟨149, true, (105627/1000000)⟩, ⟨248, true, (56517/500000)⟩, ⟨129, true, (51921/500000)⟩, ⟨145, true, (773/6250)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 49, 50, 57, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [17, 30], ⟨289, true, (11327/15625)⟩⟩, ⟨.polynomial 58, [80, 79, 9], ⟨45, true, (377253/1000000)⟩⟩, ⟨.polynomial 59, [81, 6, 37], ⟨14, true, (458323/1000000)⟩⟩, ⟨.polynomial 60, [81, 39, 21], ⟨58, true, (206111/500000)⟩⟩, ⟨.polynomial 61, [8, 80, 63], ⟨17, true, (323391/1000000)⟩⟩, ⟨.polynomial 62, [9, 41, 39], ⟨18, true, (444619/1000000)⟩⟩, ⟨.polynomial 64, [79, 77, 29], ⟨245, true, (192603/500000)⟩⟩, ⟨.polynomial 65, [80, 40, 28], ⟨246, true, (11041/31250)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (11041/31250)⟩, ⟨245, true, (192603/500000)⟩, ⟨18, true, (444619/1000000)⟩, ⟨17, true, (323391/1000000)⟩, ⟨58, true, (206111/500000)⟩, ⟨14, true, (458323/1000000)⟩, ⟨45, true, (377253/1000000)⟩, ⟨289, true, (11327/15625)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 66, [57, 78, 15], ⟨246, false, (508061/1000000)⟩⟩, ⟨.polynomial 66, [58, 1, 79], ⟨469, false, (430183/1000000)⟩⟩, ⟨.polynomial 67, [82, 80, 16], ⟨259, true, (69453/200000)⟩⟩, ⟨.polynomial 69, [44, 20, 28], ⟨268, true, (347613/1000000)⟩⟩, ⟨.polynomial 70, [44, 78, 34], ⟨134, true, (507607/1000000)⟩⟩, ⟨.polynomial 71, [79, 25, 50], ⟨138, true, (220327/500000)⟩⟩, ⟨.polynomial 72, [79, 26, 31], ⟨368, true, (67457/200000)⟩⟩, ⟨.polynomial 97, [44, 56, 95, 16, 65], ⟨29, true, (64717/500000)⟩⟩]
def state45 : List Endpoint := [⟨29, true, (64717/500000)⟩, ⟨368, true, (67457/200000)⟩, ⟨138, true, (220327/500000)⟩, ⟨134, true, (507607/1000000)⟩, ⟨268, true, (347613/1000000)⟩, ⟨259, true, (69453/200000)⟩, ⟨469, false, (430183/1000000)⟩, ⟨246, false, (508061/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 73, [42, 56, 90, 18, 63], ⟨234, true, (68347/500000)⟩⟩, ⟨.polynomial 98, [90, 16, 57, 41, 66], ⟨278, true, (7427/62500)⟩⟩, ⟨.polynomial 99, [46, 82, 16, 87, 56], ⟨345, true, (10023/62500)⟩⟩, ⟨.polynomial 8, [21, 83, 59, 61, 70], ⟨148, true, (119819/1000000)⟩⟩, ⟨.polynomial 100, [13, 59, 22, 83, 69], ⟨145, true, (31199/250000)⟩⟩, ⟨.polynomial 9, [61, 84, 22, 85, 72], ⟨489, true, (58577/500000)⟩⟩, ⟨.polynomial 10, [102, 61, 99, 24, 75], ⟨129, true, (26069/250000)⟩⟩, ⟨.polynomial 91, [10, 43, 90, 62, 34], ⟨139, true, (153097/1000000)⟩⟩]
def state46 : List Endpoint := [⟨139, true, (153097/1000000)⟩, ⟨129, true, (26069/250000)⟩, ⟨489, true, (58577/500000)⟩, ⟨145, true, (31199/250000)⟩, ⟨148, true, (119819/1000000)⟩, ⟨345, true, (10023/62500)⟩, ⟨278, true, (7427/62500)⟩, ⟨234, true, (68347/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 92, [28, 9, 60, 91, 34], ⟨36, true, (31267/200000)⟩⟩, ⟨.polynomial 101, [17, 45, 95, 60, 15], ⟨126, true, (130099/1000000)⟩⟩, ⟨.polynomial 105, [0, 43, 14, 85, 36], ⟨267, true, (64469/500000)⟩⟩, ⟨.polynomial 106, [94, 32, 12, 47, 37], ⟨369, true, (1261/8000)⟩⟩, ⟨.polynomial 14, [23, 10, 103, 53, 41], ⟨27, true, (182623/1000000)⟩⟩, ⟨.polynomial 75, [24, 41, 104, 95, 42], ⟨37, true, (138409/1000000)⟩⟩, ⟨.polynomial 107, [24, 92, 105, 10, 43], ⟨48, true, (859/6250)⟩⟩, ⟨.polynomial 76, [105, 9, 30, 100, 74], ⟨248, true, (56749/500000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (56749/500000)⟩, ⟨48, true, (859/6250)⟩, ⟨37, true, (138409/1000000)⟩, ⟨27, true, (182623/1000000)⟩, ⟨369, true, (1261/8000)⟩, ⟨267, true, (64469/500000)⟩, ⟨126, true, (130099/1000000)⟩, ⟨36, true, (31267/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 17, [33, 92, 9, 95, 80], ⟨149, true, (3321/31250)⟩⟩, ⟨.polynomial 93, [22, 11, 32, 96, 82], ⟨589, true, (61667/500000)⟩⟩, ⟨.polynomial 94, [11, 0, 33, 94, 82], ⟨189, true, (53307/500000)⟩⟩, ⟨.polynomial 19, [37, 110, 15, 6, 3, 30, 82], ⟨47, true, (75823/500000)⟩⟩, ⟨.polynomial 77, [17, 111, 100, 6, 105, 63, 52], ⟨358, true, (185489/1000000)⟩⟩, ⟨.polynomial 20, [64, 5, 112, 30, 33, 110, 95], ⟨578, true, (157783/1000000)⟩⟩, ⟨.polynomial 108, [106, 30, 69, 21, 105, 31, 88], ⟨356, true, (119879/500000)⟩⟩, ⟨.polynomial 109, [98, 7, 56, 41, 73, 112, 30], ⟨178, true, (107031/500000)⟩⟩]
def state48 : List Endpoint := [⟨178, true, (107031/500000)⟩, ⟨356, true, (119879/500000)⟩, ⟨578, true, (157783/1000000)⟩, ⟨358, true, (185489/1000000)⟩, ⟨47, true, (75823/500000)⟩, ⟨189, true, (53307/500000)⟩, ⟨589, true, (61667/500000)⟩, ⟨149, true, (3321/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨178, true, (107031/500000)⟩, ⟨356, true, (119879/500000)⟩, ⟨578, true, (157783/1000000)⟩, ⟨358, true, (185489/1000000)⟩, ⟨47, true, (75823/500000)⟩, ⟨189, true, (53307/500000)⟩, ⟨149, true, (3321/31250)⟩, ⟨248, true, (56749/500000)⟩, ⟨48, true, (859/6250)⟩, ⟨27, true, (182623/1000000)⟩, ⟨369, true, (1261/8000)⟩, ⟨267, true, (64469/500000)⟩, ⟨126, true, (130099/1000000)⟩, ⟨36, true, (31267/200000)⟩, ⟨139, true, (153097/1000000)⟩, ⟨129, true, (26069/250000)⟩, ⟨489, true, (58577/500000)⟩, ⟨145, true, (31199/250000)⟩, ⟨148, true, (119819/1000000)⟩, ⟨278, true, (7427/62500)⟩, ⟨29, true, (64717/500000)⟩, ⟨368, true, (67457/200000)⟩, ⟨138, true, (220327/500000)⟩, ⟨259, true, (69453/200000)⟩, ⟨246, false, (508061/1000000)⟩, ⟨246, true, (11041/31250)⟩, ⟨245, true, (192603/500000)⟩, ⟨17, true, (323391/1000000)⟩, ⟨14, true, (458323/1000000)⟩, ⟨45, true, (377253/1000000)⟩, ⟨289, true, (11327/15625)⟩, ⟨128, true, (141483/200000)⟩, ⟨249, true, (378087/500000)⟩, ⟨124, true, (738661/1000000)⟩, ⟨179, true, (13693/125000)⟩, ⟨16, true, (137391/1000000)⟩, ⟨689, true, (252009/1000000)⟩, ⟨279, false, (96159/200000)⟩, ⟨127, false, (245907/500000)⟩, ⟨678, true, (21513/200000)⟩, ⟨468, true, (10451/100000)⟩, ⟨169, true, (12301/125000)⟩, ⟨467, true, (138811/1000000)⟩, ⟨147, true, (291681/1000000)⟩, ⟨123, true, (101819/250000)⟩, ⟨24, true, (415287/1000000)⟩, ⟨679, true, (110513/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 29, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 54, 55, 57, 59, 60, 61, 62, 66, 69, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [39, 32, 36, 77, 46, 7, 24], ⟨789, true, (3608/15625)⟩⟩, ⟨.polynomial 102, [84, 31, 41, 21, 9, 75, 54], ⟨68, true, (53467/500000)⟩⟩, ⟨.polynomial 81, [65, 34, 44, 17, 45, 76, 39], ⟨146, true, (232791/1000000)⟩⟩, ⟨.polynomial 82, [66, 33, 42, 18, 3, 77, 40], ⟨168, true, (204957/1000000)⟩⟩, ⟨.polynomial 85, [48, 70, 26, 81, 82, 47, 55], ⟨347, true, (126271/1000000)⟩⟩, ⟨.polynomial 103, [31, 46, 72, 17, 28, 2, 58], ⟨156, true, (37321/250000)⟩⟩, ⟨.polynomial 110, [31, 40, 80, 49, 38, 69, 44], ⟨469, true, (276839/1000000)⟩⟩, ⟨.polynomial 86, [13, 18, 22, 49, 39, 70, 61], ⟨679, true, (112381/1000000)⟩⟩]
def state49 : List Endpoint := [⟨679, true, (112381/1000000)⟩, ⟨469, true, (276839/1000000)⟩, ⟨156, true, (37321/250000)⟩, ⟨347, true, (126271/1000000)⟩, ⟨168, true, (204957/1000000)⟩, ⟨146, true, (232791/1000000)⟩, ⟨68, true, (53467/500000)⟩, ⟨789, true, (3608/15625)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 104, [80, 47, 73, 77, 11, 71, 56], ⟨567, true, (12209/100000)⟩⟩, ⟨.polynomial 87, [54, 50, 37, 83, 93, 2, 63], ⟨69, true, (12463/100000)⟩⟩, ⟨.polynomial 88, [19, 14, 87], ⟨24, true, (427269/1000000)⟩⟩, ⟨.polynomial 38, [94, 46, 8], ⟨14, true, (231591/500000)⟩⟩, ⟨.polynomial 39, [95, 2, 5], ⟨49, true, (494469/1000000)⟩⟩, ⟨.polynomial 40, [95, 93, 4], ⟨57, true, (30809/100000)⟩⟩, ⟨.polynomial 46, [91, 25, 56], ⟨246, true, (360749/1000000)⟩⟩, ⟨.polynomial 47, [68, 89, 8], ⟨246, false, (15833/31250)⟩⟩]
def state50 : List Endpoint := [⟨246, false, (15833/31250)⟩, ⟨246, true, (360749/1000000)⟩, ⟨57, true, (30809/100000)⟩, ⟨49, true, (494469/1000000)⟩, ⟨14, true, (231591/500000)⟩, ⟨24, true, (427269/1000000)⟩, ⟨69, true, (12463/100000)⟩, ⟨567, true, (12209/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 111, [92, 28, 10], ⟨125, true, (372383/1000000)⟩⟩, ⟨.polynomial 49, [29, 28, 80], ⟨127, true, (352037/1000000)⟩⟩, ⟨.polynomial 112, [30, 69, 14], ⟨268, false, (252137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [80, 38, 98, 28, 48, 45, 87], ⟨457, true, (25171/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [81, 39, 99, 29, 8, 53, 38], ⟨147, true, (147341/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [82, 40, 100, 30, 104, 6, 61], ⟨467, true, (141007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [83, 41, 101, 31, 9, 54, 38], ⟨479, true, (302527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [83, 24, 105, 36, 82, 72], ⟨368, false, (125953/250000)⟩⟩]
def state51 : List Endpoint := [⟨368, false, (125953/250000)⟩, ⟨479, true, (302527/1000000)⟩, ⟨467, true, (141007/1000000)⟩, ⟨147, true, (147341/500000)⟩, ⟨457, true, (25171/125000)⟩, ⟨268, false, (252137/500000)⟩, ⟨127, true, (352037/1000000)⟩, ⟨125, true, (372383/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 25, 106, 37, 105, 38, 88], ⟨169, true, (6211/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 35, 15, 38, 33, 98, 41], ⟨468, true, (26461/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [82, 19, 16, 109, 105, 92, 25], ⟨678, true, (108281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [81, 6, 9, 104, 89, 15], ⟨47, false, (29051/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 7, 10, 105, 82], ⟨127, false, (488813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [83, 8, 11, 106, 36, 60], ⟨278, true, (24129/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [84, 9, 12, 107, 83, 45], ⟨279, false, (119437/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [85, 10, 13, 108, 85], ⟨147, false, (215729/500000)⟩⟩]
def state52 : List Endpoint := [⟨147, false, (215729/500000)⟩, ⟨279, false, (119437/250000)⟩, ⟨278, true, (24129/200000)⟩, ⟨127, false, (488813/1000000)⟩, ⟨47, false, (29051/100000)⟩, ⟨678, true, (108281/1000000)⟩, ⟨468, true, (26461/250000)⟩, ⟨169, true, (6211/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨147, false, (215729/500000)⟩, ⟨279, false, (119437/250000)⟩, ⟨278, true, (24129/200000)⟩, ⟨127, false, (488813/1000000)⟩, ⟨47, false, (29051/100000)⟩, ⟨678, true, (108281/1000000)⟩, ⟨468, true, (26461/250000)⟩, ⟨169, true, (6211/62500)⟩, ⟨368, false, (125953/250000)⟩, ⟨479, true, (302527/1000000)⟩, ⟨467, true, (141007/1000000)⟩, ⟨147, true, (147341/500000)⟩, ⟨457, true, (25171/125000)⟩, ⟨268, false, (252137/500000)⟩, ⟨127, true, (352037/1000000)⟩, ⟨125, true, (372383/1000000)⟩, ⟨246, false, (15833/31250)⟩, ⟨246, true, (360749/1000000)⟩, ⟨57, true, (30809/100000)⟩, ⟨24, true, (427269/1000000)⟩, ⟨679, true, (112381/1000000)⟩, ⟨469, true, (276839/1000000)⟩, ⟨347, true, (126271/1000000)⟩, ⟨168, true, (204957/1000000)⟩, ⟨146, true, (232791/1000000)⟩, ⟨68, true, (53467/500000)⟩, ⟨789, true, (3608/15625)⟩, ⟨178, true, (107031/500000)⟩, ⟨578, true, (157783/1000000)⟩, ⟨189, true, (53307/500000)⟩, ⟨149, true, (3321/31250)⟩, ⟨248, true, (56749/500000)⟩, ⟨267, true, (64469/500000)⟩, ⟨126, true, (130099/1000000)⟩, ⟨139, true, (153097/1000000)⟩, ⟨145, true, (31199/250000)⟩, ⟨148, true, (119819/1000000)⟩, ⟨368, true, (67457/200000)⟩, ⟨259, true, (69453/200000)⟩, ⟨17, true, (323391/1000000)⟩, ⟨289, true, (11327/15625)⟩, ⟨249, true, (378087/500000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 27, 28, 29, 30, 31, 32, 34, 37, 38, 39, 43, 44, 46, 49, 50, 53, 55, 59, 62, 64, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 11, 14, 69, 38, 60, 57], ⟨579, true, (35697/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [49, 12, 15, 70, 46, 37], ⟨178, false, (365039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [18, 12, 34, 71, 72, 67, 39], ⟨378, true, (1723/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 24, 69, 20, 51, 33], ⟨146, false, (189503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,8, false⟩, [51, 25, 70, 21, 49, 40, 33], ⟨168, false, (348227/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [8, 61, 37, 38, 46, 35, 14], ⟨469, true, (141077/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [9, 62, 38, 39, 44, 63, 5], ⟨569, true, (164127/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 8,9, false⟩, [10, 63, 39, 40, 47, 36, 33], ⟨689, true, (128667/500000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (128667/500000)⟩, ⟨569, true, (164127/1000000)⟩, ⟨469, true, (141077/500000)⟩, ⟨168, false, (348227/1000000)⟩, ⟨146, false, (189503/500000)⟩, ⟨378, true, (1723/12500)⟩, ⟨178, false, (365039/1000000)⟩, ⟨579, true, (35697/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [9, 28, 74, 40, 84, 47, 81], ⟨16, true, (17231/125000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [17, 14, 6, 71, 43, 16, 38], ⟨179, true, (112257/1000000)⟩⟩, ⟨.polynomial 0, [20, 66], ⟨124, true, (740857/1000000)⟩⟩, ⟨.polynomial 52, [21, 31], ⟨249, true, (380119/500000)⟩⟩, ⟨.polynomial 53, [68, 17], ⟨128, true, (708131/1000000)⟩⟩, ⟨.polynomial 54, [18, 33], ⟨289, true, (90939/125000)⟩⟩, ⟨.polynomial 59, [89, 5, 38], ⟨14, true, (463639/1000000)⟩⟩, ⟨.polynomial 61, [6, 87, 71], ⟨17, true, (40481/125000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (40481/125000)⟩, ⟨14, true, (463639/1000000)⟩, ⟨289, true, (90939/125000)⟩, ⟨128, true, (708131/1000000)⟩, ⟨249, true, (380119/500000)⟩, ⟨124, true, (740857/1000000)⟩, ⟨179, true, (112257/1000000)⟩, ⟨16, true, (17231/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [7, 41, 39], ⟨18, true, (449739/1000000)⟩⟩, ⟨.polynomial 64, [86, 84, 29], ⟨245, true, (48421/125000)⟩⟩, ⟨.polynomial 65, [87, 50, 28], ⟨246, true, (72589/200000)⟩⟩, ⟨.polynomial 66, [66, 85, 13], ⟨246, false, (501341/1000000)⟩⟩, ⟨.polynomial 66, [67, 1, 86], ⟨469, false, (8411/20000)⟩⟩, ⟨.polynomial 113, [88, 23, 49], ⟨258, true, (92857/250000)⟩⟩, ⟨.polynomial 67, [90, 88, 15], ⟨259, true, (350127/1000000)⟩⟩, ⟨.polynomial 69, [55, 25, 28], ⟨268, true, (44733/125000)⟩⟩]
def state55 : List Endpoint := [⟨268, true, (44733/125000)⟩, ⟨259, true, (350127/1000000)⟩, ⟨258, true, (92857/250000)⟩, ⟨469, false, (8411/20000)⟩, ⟨246, false, (501341/1000000)⟩, ⟨246, true, (72589/200000)⟩, ⟨245, true, (48421/125000)⟩, ⟨18, true, (449739/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 70, [46, 87, 35], ⟨134, true, (513953/1000000)⟩⟩, ⟨.polynomial 72, [87, 22, 30], ⟨368, true, (339121/1000000)⟩⟩, ⟨.polynomial 5, [95, 13, 57, 40, 74], ⟨278, true, (120721/1000000)⟩⟩, ⟨.polynomial 8, [16, 88, 58, 62, 76], ⟨148, true, (60191/500000)⟩⟩, ⟨.polynomial 100, [10, 58, 17, 88, 75], ⟨145, true, (5023/40000)⟩⟩, ⟨.polynomial 9, [60, 89, 17, 90, 78], ⟨489, true, (29441/250000)⟩⟩, ⟨.polynomial 10, [106, 60, 103, 19, 81], ⟨129, true, (104627/1000000)⟩⟩, ⟨.polynomial 91, [6, 38, 95, 61, 27], ⟨139, true, (40209/250000)⟩⟩]
def state56 : List Endpoint := [⟨139, true, (40209/250000)⟩, ⟨129, true, (104627/1000000)⟩, ⟨489, true, (29441/250000)⟩, ⟨145, true, (5023/40000)⟩, ⟨148, true, (60191/500000)⟩, ⟨278, true, (120721/1000000)⟩, ⟨368, true, (339121/1000000)⟩, ⟨134, true, (513953/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 92, [23, 6, 57, 96, 27], ⟨36, true, (162801/1000000)⟩⟩, ⟨.polynomial 13, [66, 7, 9, 97, 28], ⟨236, true, (22227/100000)⟩⟩, ⟨.polynomial 101, [15, 41, 100, 58, 13], ⟨126, true, (137243/1000000)⟩⟩, ⟨.polynomial 105, [0, 40, 11, 91, 30], ⟨267, true, (138249/1000000)⟩⟩, ⟨.polynomial 106, [100, 28, 10, 43, 31], ⟨369, true, (82751/500000)⟩⟩, ⟨.polynomial 14, [21, 10, 108, 51, 35], ⟨27, true, (98393/500000)⟩⟩, ⟨.polynomial 114, [56, 97, 109, 50, 42], ⟨578, true, (163091/1000000)⟩⟩, ⟨.polynomial 115, [23, 98, 110, 50, 37], ⟨47, true, (157581/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (157581/1000000)⟩, ⟨578, true, (163091/1000000)⟩, ⟨27, true, (98393/500000)⟩, ⟨369, true, (82751/500000)⟩, ⟨267, true, (138249/1000000)⟩, ⟨126, true, (137243/1000000)⟩, ⟨236, true, (22227/100000)⟩, ⟨36, true, (162801/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨47, true, (157581/1000000)⟩, ⟨578, true, (163091/1000000)⟩, ⟨27, true, (98393/500000)⟩, ⟨369, true, (82751/500000)⟩, ⟨267, true, (138249/1000000)⟩, ⟨126, true, (137243/1000000)⟩, ⟨236, true, (22227/100000)⟩, ⟨36, true, (162801/1000000)⟩, ⟨139, true, (40209/250000)⟩, ⟨129, true, (104627/1000000)⟩, ⟨489, true, (29441/250000)⟩, ⟨145, true, (5023/40000)⟩, ⟨148, true, (60191/500000)⟩, ⟨368, true, (339121/1000000)⟩, ⟨259, true, (350127/1000000)⟩, ⟨258, true, (92857/250000)⟩, ⟨246, false, (501341/1000000)⟩, ⟨246, true, (72589/200000)⟩, ⟨245, true, (48421/125000)⟩, ⟨18, true, (449739/1000000)⟩, ⟨17, true, (40481/125000)⟩, ⟨14, true, (463639/1000000)⟩, ⟨289, true, (90939/125000)⟩, ⟨128, true, (708131/1000000)⟩, ⟨249, true, (380119/500000)⟩, ⟨124, true, (740857/1000000)⟩, ⟨179, true, (112257/1000000)⟩, ⟨16, true, (17231/125000)⟩, ⟨689, true, (128667/500000)⟩, ⟨178, false, (365039/1000000)⟩, ⟨147, false, (215729/500000)⟩, ⟨279, false, (119437/250000)⟩, ⟨127, false, (488813/1000000)⟩, ⟨678, true, (108281/1000000)⟩, ⟨468, true, (26461/250000)⟩, ⟨169, true, (6211/62500)⟩, ⟨467, true, (141007/1000000)⟩, ⟨147, true, (147341/500000)⟩, ⟨268, false, (252137/500000)⟩, ⟨127, true, (352037/1000000)⟩, ⟨125, true, (372383/1000000)⟩, ⟨24, true, (427269/1000000)⟩, ⟨679, true, (112381/1000000)⟩, ⟨168, true, (204957/1000000)⟩, ⟨178, true, (107031/500000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 38, 40, 41, 43, 45, 46, 47, 50, 51, 53, 54, 55, 59, 60, 63, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 116, [72, 44, 39, 62, 30], ⟨278, true, (122021/1000000)⟩⟩, ⟨.polynomial 107, [20, 63, 75, 13, 30], ⟨48, true, (4539/31250)⟩⟩, ⟨.polynomial 76, [75, 12, 24, 70, 47], ⟨248, true, (14241/125000)⟩⟩, ⟨.polynomial 17, [27, 63, 12, 66, 52], ⟨149, true, (106817/1000000)⟩⟩, ⟨.polynomial 93, [18, 14, 26, 67, 54], ⟨589, true, (62117/500000)⟩⟩, ⟨.polynomial 94, [14, 0, 27, 65, 54], ⟨189, true, (21423/200000)⟩⟩, ⟨.polynomial 109, [65, 3, 39, 31, 49, 78, 22], ⟨178, true, (109583/500000)⟩⟩, ⟨.polynomial 96, [40, 31, 35, 79, 49, 4, 23], ⟨789, true, (7421/31250)⟩⟩]
def state58 : List Endpoint := [⟨789, true, (7421/31250)⟩, ⟨178, true, (109583/500000)⟩, ⟨189, true, (21423/200000)⟩, ⟨589, true, (62117/500000)⟩, ⟨149, true, (106817/1000000)⟩, ⟨248, true, (14241/125000)⟩, ⟨48, true, (4539/31250)⟩, ⟨278, true, (122021/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 117, [86, 31, 42, 87, 6, 13, 59], ⟨68, true, (109109/1000000)⟩⟩, ⟨.polynomial 81, [68, 33, 45, 18, 46, 78, 40], ⟨146, true, (118117/500000)⟩⟩, ⟨.polynomial 82, [69, 32, 43, 19, 3, 79, 41], ⟨168, true, (207997/1000000)⟩⟩, ⟨.polynomial 118, [51, 24, 72, 17, 26, 78, 59], ⟨356, true, (124197/500000)⟩⟩, ⟨.polynomial 119, [18, 74, 25, 84, 85, 48, 50], ⟨347, true, (64769/500000)⟩⟩, ⟨.polynomial 103, [31, 48, 76, 18, 27, 3, 63], ⟨156, true, (9553/62500)⟩⟩, ⟨.polynomial 110, [31, 40, 83, 51, 38, 73, 46], ⟨469, true, (35507/125000)⟩⟩, ⟨.polynomial 86, [11, 19, 24, 51, 39, 74, 66], ⟨679, true, (14293/125000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (14293/125000)⟩, ⟨469, true, (35507/125000)⟩, ⟨156, true, (9553/62500)⟩, ⟨347, true, (64769/500000)⟩, ⟨356, true, (124197/500000)⟩, ⟨168, true, (207997/1000000)⟩, ⟨146, true, (118117/500000)⟩, ⟨68, true, (109109/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 87, [57, 51, 37, 85, 95, 1, 67], ⟨69, true, (127777/1000000)⟩⟩, ⟨.polynomial 88, [19, 17, 89], ⟨24, true, (447367/1000000)⟩⟩, ⟨.polynomial 38, [96, 45, 8], ⟨14, true, (233541/500000)⟩⟩, ⟨.polynomial 39, [97, 2, 4], ⟨49, true, (504833/1000000)⟩⟩, ⟨.polynomial 46, [92, 24, 56], ⟨246, true, (11633/31250)⟩⟩, ⟨.polynomial 47, [71, 90, 6], ⟨246, false, (499439/1000000)⟩⟩, ⟨.polynomial 111, [93, 27, 8], ⟨125, true, (383091/1000000)⟩⟩, ⟨.polynomial 49, [28, 27, 82], ⟨127, true, (92123/250000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (92123/250000)⟩, ⟨125, true, (383091/1000000)⟩, ⟨246, false, (499439/1000000)⟩, ⟨246, true, (11633/31250)⟩, ⟨49, true, (504833/1000000)⟩, ⟨14, true, (233541/500000)⟩, ⟨24, true, (447367/1000000)⟩, ⟨69, true, (127777/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 120, [0, 23, 17], ⟨128, true, (709679/1000000)⟩⟩, ⟨.polynomial 50, [29, 24, 58], ⟨268, true, (368551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [84, 25, 100, 28, 7, 51, 38], ⟨147, true, (149093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [85, 26, 101, 29, 105, 6, 61], ⟨467, true, (71833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [86, 27, 102, 30, 8, 52, 38], ⟨479, true, (307963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [86, 17, 106, 36, 85, 75], ⟨368, false, (50351/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 18, 107, 37, 106, 38, 90], ⟨169, true, (100197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 34, 14, 38, 29, 99, 41], ⟨468, true, (21621/200000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (21621/200000)⟩, ⟨169, true, (100197/1000000)⟩, ⟨368, false, (50351/100000)⟩, ⟨479, true, (307963/1000000)⟩, ⟨467, true, (71833/500000)⟩, ⟨147, true, (149093/500000)⟩, ⟨268, true, (368551/1000000)⟩, ⟨128, true, (709679/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨468, true, (21621/200000)⟩, ⟨169, true, (100197/1000000)⟩, ⟨368, false, (50351/100000)⟩, ⟨479, true, (307963/1000000)⟩, ⟨467, true, (71833/500000)⟩, ⟨147, true, (149093/500000)⟩, ⟨268, true, (368551/1000000)⟩, ⟨128, true, (709679/1000000)⟩, ⟨127, true, (92123/250000)⟩, ⟨125, true, (383091/1000000)⟩, ⟨246, false, (499439/1000000)⟩, ⟨246, true, (11633/31250)⟩, ⟨24, true, (447367/1000000)⟩, ⟨69, true, (127777/1000000)⟩, ⟨679, true, (14293/125000)⟩, ⟨469, true, (35507/125000)⟩, ⟨347, true, (64769/500000)⟩, ⟨168, true, (207997/1000000)⟩, ⟨146, true, (118117/500000)⟩, ⟨68, true, (109109/1000000)⟩, ⟨789, true, (7421/31250)⟩, ⟨178, true, (109583/500000)⟩, ⟨189, true, (21423/200000)⟩, ⟨149, true, (106817/1000000)⟩, ⟨248, true, (14241/125000)⟩, ⟨47, true, (157581/1000000)⟩, ⟨578, true, (163091/1000000)⟩, ⟨267, true, (138249/1000000)⟩, ⟨126, true, (137243/1000000)⟩, ⟨139, true, (40209/250000)⟩, ⟨129, true, (104627/1000000)⟩, ⟨145, true, (5023/40000)⟩, ⟨148, true, (60191/500000)⟩, ⟨368, true, (339121/1000000)⟩, ⟨17, true, (40481/125000)⟩, ⟨249, true, (380119/500000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 36, 37, 40, 41, 43, 44, 45, 52, 56, 77, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 7,8, false⟩, [43, 15, 13, 65, 61, 50, 20], ⟨678, true, (109007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [42, 19, 29, 12, 39, 33], ⟨168, false, (66517/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [43, 7, 10, 61, 14, 68], ⟨27, true, (197947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [44, 8, 11, 62, 44], ⟨127, false, (485309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [45, 9, 12, 63, 28, 11], ⟨278, true, (123197/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [46, 10, 13, 64, 45, 35], ⟨279, false, (474207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [47, 11, 14, 65, 47], ⟨147, false, (415003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [48, 12, 15, 66, 45, 39], ⟨178, false, (69359/200000)⟩⟩]
def state62 : List Endpoint := [⟨178, false, (69359/200000)⟩, ⟨147, false, (415003/1000000)⟩, ⟨279, false, (474207/1000000)⟩, ⟨278, true, (123197/1000000)⟩, ⟨127, false, (485309/1000000)⟩, ⟨27, true, (197947/1000000)⟩, ⟨168, false, (66517/200000)⟩, ⟨678, true, (109007/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [18, 12, 35, 67, 68, 64, 41], ⟨378, true, (138829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [49, 24, 66, 20, 50, 32], ⟨146, false, (22867/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [6, 57, 37, 38, 45, 33, 13], ⟨469, true, (57783/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [5, 25, 68, 38, 77, 45, 74], ⟨16, true, (138273/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 1,9, true⟩, [14, 11, 3, 65, 41, 13, 34], ⟨179, true, (57301/500000)⟩⟩, ⟨.polynomial 52, [17, 27], ⟨249, true, (38243/50000)⟩⟩, ⟨.polynomial 54, [13, 28], ⟨289, true, (730201/1000000)⟩⟩, ⟨.polynomial 55, [12, 40, 74], ⟨24, true, (28033/62500)⟩⟩]
def state63 : List Endpoint := [⟨24, true, (28033/62500)⟩, ⟨289, true, (730201/1000000)⟩, ⟨249, true, (38243/50000)⟩, ⟨179, true, (57301/500000)⟩, ⟨16, true, (138273/1000000)⟩, ⟨469, true, (57783/200000)⟩, ⟨146, false, (22867/62500)⟩, ⟨378, true, (138829/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 61, [4, 78, 63], ⟨17, true, (324273/1000000)⟩⟩, ⟨.polynomial 62, [5, 36, 34], ⟨18, true, (455379/1000000)⟩⟩, ⟨.polynomial 121, [77, 26, 23], ⟨124, true, (379839/500000)⟩⟩, ⟨.polynomial 65, [78, 46, 23], ⟨246, true, (74983/200000)⟩⟩, ⟨.polynomial 66, [60, 77, 9], ⟨246, false, (24729/50000)⟩⟩, ⟨.polynomial 66, [61, 1, 78], ⟨469, false, (20429/50000)⟩⟩, ⟨.polynomial 113, [80, 17, 48], ⟨258, true, (47411/125000)⟩⟩, ⟨.polynomial 1, [51, 29, 40], ⟨128, true, (713791/1000000)⟩⟩]
def state64 : List Endpoint := [⟨128, true, (713791/1000000)⟩, ⟨258, true, (47411/125000)⟩, ⟨469, false, (20429/50000)⟩, ⟨246, false, (24729/50000)⟩, ⟨246, true, (74983/200000)⟩, ⟨124, true, (379839/500000)⟩, ⟨18, true, (455379/1000000)⟩, ⟨17, true, (324273/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [51, 19, 23], ⟨268, true, (370453/1000000)⟩⟩, ⟨.polynomial 70, [41, 79, 30], ⟨134, true, (130181/250000)⟩⟩, ⟨.polynomial 72, [79, 17, 25], ⟨368, true, (85209/250000)⟩⟩, ⟨.polynomial 8, [8, 79, 51, 58, 69], ⟨148, true, (197/1600)⟩⟩, ⟨.polynomial 9, [52, 79, 14, 80, 70], ⟨489, true, (23689/200000)⟩⟩, ⟨.polynomial 10, [95, 52, 92, 10, 73], ⟨129, true, (107019/1000000)⟩⟩, ⟨.polynomial 91, [4, 31, 85, 53, 20], ⟨139, true, (33951/200000)⟩⟩, ⟨.polynomial 92, [19, 4, 50, 86, 29], ⟨36, true, (172213/1000000)⟩⟩]
def state65 : List Endpoint := [⟨36, true, (172213/1000000)⟩, ⟨139, true, (33951/200000)⟩, ⟨129, true, (107019/1000000)⟩, ⟨489, true, (23689/200000)⟩, ⟨148, true, (197/1600)⟩, ⟨368, true, (85209/250000)⟩, ⟨134, true, (130181/250000)⟩, ⟨268, true, (370453/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨36, true, (172213/1000000)⟩, ⟨139, true, (33951/200000)⟩, ⟨129, true, (107019/1000000)⟩, ⟨489, true, (23689/200000)⟩, ⟨148, true, (197/1600)⟩, ⟨368, true, (85209/250000)⟩, ⟨268, true, (370453/1000000)⟩, ⟨128, true, (713791/1000000)⟩, ⟨258, true, (47411/125000)⟩, ⟨469, false, (20429/50000)⟩, ⟨246, false, (24729/50000)⟩, ⟨246, true, (74983/200000)⟩, ⟨124, true, (379839/500000)⟩, ⟨18, true, (455379/1000000)⟩, ⟨17, true, (324273/1000000)⟩, ⟨24, true, (28033/62500)⟩, ⟨289, true, (730201/1000000)⟩, ⟨249, true, (38243/50000)⟩, ⟨179, true, (57301/500000)⟩, ⟨16, true, (138273/1000000)⟩, ⟨146, false, (22867/62500)⟩, ⟨178, false, (69359/200000)⟩, ⟨147, false, (415003/1000000)⟩, ⟨279, false, (474207/1000000)⟩, ⟨127, false, (485309/1000000)⟩, ⟨168, false, (66517/200000)⟩, ⟨678, true, (109007/1000000)⟩, ⟨468, true, (21621/200000)⟩, ⟨169, true, (100197/1000000)⟩, ⟨467, true, (71833/500000)⟩, ⟨147, true, (149093/500000)⟩, ⟨127, true, (92123/250000)⟩, ⟨125, true, (383091/1000000)⟩, ⟨168, true, (207997/1000000)⟩, ⟨146, true, (118117/500000)⟩, ⟨178, true, (109583/500000)⟩, ⟨126, true, (137243/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 30, 31, 32, 33, 36, 37, 40, 41, 49, 50, 53, 60, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 13, [36, 5, 6, 51, 25], ⟨236, true, (61059/250000)⟩⟩, ⟨.polynomial 101, [12, 29, 54, 35, 10], ⟨126, true, (9107/62500)⟩⟩, ⟨.polynomial 105, [0, 28, 8, 48, 27], ⟨267, true, (151347/1000000)⟩⟩, ⟨.polynomial 115, [17, 52, 59, 33, 24], ⟨47, true, (41731/250000)⟩⟩, ⟨.polynomial 116, [58, 39, 35, 53, 26], ⟨278, true, (131691/1000000)⟩⟩, ⟨.polynomial 107, [18, 54, 61, 9, 26], ⟨48, true, (155137/1000000)⟩⟩, ⟨.polynomial 76, [61, 9, 22, 58, 43], ⟨248, true, (57191/500000)⟩⟩, ⟨.polynomial 17, [24, 54, 9, 57, 47], ⟨149, true, (107683/1000000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (107683/1000000)⟩, ⟨248, true, (57191/500000)⟩, ⟨48, true, (155137/1000000)⟩, ⟨278, true, (131691/1000000)⟩, ⟨47, true, (41731/250000)⟩, ⟨267, true, (151347/1000000)⟩, ⟨126, true, (9107/62500)⟩, ⟨236, true, (61059/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 95, [20, 64, 39, 2, 62, 21, 53], ⟨147, true, (151269/500000)⟩⟩, ⟨.polynomial 109, [55, 2, 35, 21, 42, 63, 19], ⟨178, true, (45611/200000)⟩⟩, ⟨.polynomial 117, [69, 17, 37, 70, 4, 8, 52], ⟨68, true, (112997/1000000)⟩⟩, ⟨.polynomial 81, [57, 28, 40, 13, 2, 64, 34], ⟨146, true, (241757/1000000)⟩⟩, ⟨.polynomial 82, [58, 28, 38, 14, 2, 65, 35], ⟨168, true, (21253/100000)⟩⟩, ⟨.polynomial 118, [45, 18, 61, 12, 21, 64, 52], ⟨356, true, (129993/500000)⟩⟩, ⟨.polynomial 122, [29, 60, 68, 33, 10, 12, 34], ⟨27, true, (53909/250000)⟩⟩, ⟨.polynomial 110, [26, 33, 68, 6, 32, 61, 39], ⟨469, true, (293079/1000000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (293079/1000000)⟩, ⟨27, true, (53909/250000)⟩, ⟨356, true, (129993/500000)⟩, ⟨168, true, (21253/100000)⟩, ⟨146, true, (241757/1000000)⟩, ⟨68, true, (112997/1000000)⟩, ⟨178, true, (45611/200000)⟩, ⟨147, true, (151269/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨469, true, (293079/1000000)⟩, ⟨27, true, (53909/250000)⟩, ⟨356, true, (129993/500000)⟩, ⟨168, true, (21253/100000)⟩, ⟨146, true, (241757/1000000)⟩, ⟨68, true, (112997/1000000)⟩, ⟨178, true, (45611/200000)⟩, ⟨147, true, (151269/500000)⟩, ⟨149, true, (107683/1000000)⟩, ⟨278, true, (131691/1000000)⟩, ⟨267, true, (151347/1000000)⟩, ⟨126, true, (9107/62500)⟩, ⟨36, true, (172213/1000000)⟩, ⟨139, true, (33951/200000)⟩, ⟨129, true, (107019/1000000)⟩, ⟨489, true, (23689/200000)⟩, ⟨148, true, (197/1600)⟩, ⟨17, true, (324273/1000000)⟩, ⟨249, true, (38243/50000)⟩, ⟨16, true, (138273/1000000)⟩, ⟨678, true, (109007/1000000)⟩, ⟨468, true, (21621/200000)⟩, ⟨467, true, (71833/500000)⟩, ⟨127, true, (92123/250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 16, 17, 18, 19, 20, 30, 33, 35, 42, 43, 45, 47, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 69, 70, 72, 73, 74, 75, 76] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 86, [8, 10, 14, 22, 18, 31, 27], ⟨679, true, (11729/100000)⟩⟩, ⟨.polynomial 38, [40, 20, 5], ⟨14, true, (47303/100000)⟩⟩, ⟨.polynomial 42, [21, 7, 5], ⟨18, true, (2319/5000)⟩⟩, ⟨.polynomial 123, [38, 26, 10], ⟨124, true, (76403/100000)⟩⟩, ⟨.polynomial 46, [39, 14, 26], ⟨246, true, (388013/1000000)⟩⟩, ⟨.polynomial 49, [16, 15, 36], ⟨127, true, (390059/1000000)⟩⟩, ⟨.polynomial 120, [0, 15, 12], ⟨128, true, (149961/200000)⟩⟩, ⟨.polynomial 120, [1, 32, 16], ⟨178, false, (15879/50000)⟩⟩]
def state68 : List Endpoint := [⟨178, false, (15879/50000)⟩, ⟨128, true, (149961/200000)⟩, ⟨127, true, (390059/1000000)⟩, ⟨246, true, (388013/1000000)⟩, ⟨124, true, (76403/100000)⟩, ⟨18, true, (2319/5000)⟩, ⟨14, true, (47303/100000)⟩, ⟨679, true, (11729/100000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 50, [18, 17, 28], ⟨268, true, (78409/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [39, 18, 45, 10, 7, 5, 25], ⟨147, true, (155509/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [40, 19, 46, 11, 49, 5, 31], ⟨467, true, (147569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [41, 20, 47, 12, 8, 4], ⟨178, true, (46513/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [41, 14, 50, 24, 49, 25, 44], ⟨169, true, (12643/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [41, 17, 32, 52, 49, 46, 1], ⟨678, true, (110237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [41, 4, 8, 49, 41], ⟨127, false, (472477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [42, 5, 9, 50, 41, 29], ⟨279, false, (461121/1000000)⟩⟩]
def state69 : List Endpoint := [⟨279, false, (461121/1000000)⟩, ⟨127, false, (472477/1000000)⟩, ⟨678, true, (110237/1000000)⟩, ⟨169, true, (12643/125000)⟩, ⟨178, true, (46513/200000)⟩, ⟨467, true, (147569/1000000)⟩, ⟨147, true, (155509/500000)⟩, ⟨268, true, (78409/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [43, 6, 10, 51, 43], ⟨147, false, (98359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [43, 17, 51, 12, 41, 32], ⟨689, false, (191457/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, false⟩, [3, 49, 28, 29, 53, 1], ⟨467, false, (176353/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [4, 50, 29, 30, 12, 7], ⟨168, true, (21931/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [45, 0, 11, 31, 45], ⟨268, false, (118577/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [46, 1, 12, 32, 46], ⟨168, false, (301573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 6,9, false⟩, [1, 8, 31, 32, 56, 4], ⟨679, false, (165989/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [7, 22, 57, 33, 63, 40, 60], ⟨16, true, (139643/1000000)⟩⟩]
def state70 : List Endpoint := [⟨16, true, (139643/1000000)⟩, ⟨679, false, (165989/1000000)⟩, ⟨168, false, (301573/1000000)⟩, ⟨268, false, (118577/250000)⟩, ⟨168, true, (21931/100000)⟩, ⟨467, false, (176353/1000000)⟩, ⟨689, false, (191457/500000)⟩, ⟨147, false, (98359/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨16, true, (139643/1000000)⟩, ⟨679, false, (165989/1000000)⟩, ⟨168, false, (301573/1000000)⟩, ⟨168, true, (21931/100000)⟩, ⟨467, false, (176353/1000000)⟩, ⟨127, false, (472477/1000000)⟩, ⟨678, true, (110237/1000000)⟩, ⟨169, true, (12643/125000)⟩, ⟨467, true, (147569/1000000)⟩, ⟨147, true, (155509/500000)⟩, ⟨268, true, (78409/200000)⟩, ⟨178, false, (15879/50000)⟩, ⟨127, true, (390059/1000000)⟩, ⟨68, true, (112997/1000000)⟩, ⟨278, true, (131691/1000000)⟩, ⟨267, true, (151347/1000000)⟩, ⟨126, true, (9107/62500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 4, 5, 9, 10, 11, 13, 14, 15, 16, 18, 29, 33, 34, 35, 49, 50, 54, 55, 57, 58, 59, 60] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 62, [0, 13, 3], ⟨18, true, (9439/20000)⟩⟩, ⟨.polynomial 121, [24, 13, 10], ⟨124, true, (794077/1000000)⟩⟩, ⟨.polynomial 65, [25, 17, 10], ⟨246, true, (97979/250000)⟩⟩, ⟨.polynomial 66, [21, 0, 25], ⟨469, false, (391579/1000000)⟩⟩, ⟨.polynomial 1, [20, 14, 7], ⟨128, true, (757067/1000000)⟩⟩, ⟨.polynomial 69, [20, 19, 11], ⟨268, true, (15731/40000)⟩⟩, ⟨.polynomial 124, [4, 26, 22, 15, 11], ⟨146, true, (12611/50000)⟩⟩, ⟨.polynomial 101, [4, 14, 29, 0, 3], ⟨126, true, (161133/1000000)⟩⟩]
def state71 : List Endpoint := [⟨126, true, (161133/1000000)⟩, ⟨146, true, (12611/50000)⟩, ⟨268, true, (15731/40000)⟩, ⟨128, true, (757067/1000000)⟩, ⟨469, false, (391579/1000000)⟩, ⟨246, true, (97979/250000)⟩, ⟨124, true, (794077/1000000)⟩, ⟨18, true, (9439/20000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 105, [0, 14, 2, 28, 10], ⟨267, true, (180179/1000000)⟩⟩, ⟨.polynomial 125, [0, 16, 31, 29, 10], ⟨126, true, (20237/125000)⟩⟩, ⟨.polynomial 126, [33, 16, 1, 31, 14], ⟨278, true, (153151/1000000)⟩⟩, ⟨.polynomial 127, [23, 17, 0, 31, 22], ⟨267, true, (45061/250000)⟩⟩, ⟨.polynomial 128, [11, 1, 36, 7, 31], ⟨178, true, (253681/1000000)⟩⟩, ⟨.polynomial 49, [3, 1, 33], ⟨127, true, (21757/50000)⟩⟩, ⟨.polynomial 120, [31, 3, 1], ⟨127, false, (216249/500000)⟩⟩]
def state72 : List Endpoint := [⟨127, false, (216249/500000)⟩, ⟨127, true, (21757/50000)⟩, ⟨178, true, (253681/1000000)⟩, ⟨267, true, (45061/250000)⟩, ⟨278, true, (153151/1000000)⟩, ⟨126, true, (20237/125000)⟩, ⟨267, true, (180179/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact false_of_endpoints (index := areaIndex (2,1,7))
    (l := 1) (u := 0) (low := (21757/50000)) (high := (216249/500000))
    hstate72 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRmpppp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppmp
