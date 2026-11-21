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

/-! The scalar contradiction of the HA/CR route Rmppppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppmmp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (6,9,0) true, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (4,7,0) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(1,[124, 278]), (-1,[247, 128]), (-1,[248, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 5 0 2 7 8
def clause : Clause := [[(-1,[27, 458]), (-1,[278, 45]), (-1,[78, 245]), (1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(-1,[124, 678]), (-1,[148, 267]), (1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (1,[578, 24]), (-1,[78, 245]), (-1,[58, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 76, 71], ⟨356, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [5, 52, 47], ⟨168, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [6, 52, 46], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [81, 74, 80, 76, 17], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 4, [59, 53, 58, 54, 11], ⟨278, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [82, 40, 1, 43, 4], ⟨37, true, (22241/200000)⟩⟩, ⟨.polynomial 6, [62, 38, 60, 39, 14], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 7, [84, 38, 75, 50, 21], ⟨359, true, (22037/200000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (22037/200000)⟩, ⟨148, true, (22037/200000)⟩, ⟨37, true, (22241/200000)⟩, ⟨278, true, (103239/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨178, false, (46733/100000)⟩, ⟨168, false, (46733/100000)⟩, ⟨356, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 45, 59, 50, 17], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 9, [69, 37, 57, 48, 14], ⟨139, true, (35263/200000)⟩⟩, ⟨.polynomial 10, [66, 38, 58, 43, 15], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 11, [62, 45, 57, 48, 9], ⟨236, true, (111043/1000000)⟩⟩, ⟨.polynomial 12, [78, 7, 73, 62, 9], ⟨27, true, (29289/250000)⟩⟩, ⟨.polynomial 13, [88, 45, 82, 53, 15], ⟨48, true, (19549/200000)⟩⟩, ⟨.polynomial 14, [72, 7, 63, 54, 15], ⟨248, true, (10839/100000)⟩⟩, ⟨.polynomial 15, [68, 43, 63, 46, 15], ⟨259, true, (19549/200000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (19549/200000)⟩, ⟨248, true, (10839/100000)⟩, ⟨48, true, (19549/200000)⟩, ⟨27, true, (29289/250000)⟩, ⟨236, true, (111043/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨139, true, (35263/200000)⟩, ⟨146, true, (159429/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [43, 97, 61, 93, 0, 12, 31], ⟨256, true, (20507/200000)⟩⟩, ⟨.polynomial 17, [10, 96, 66, 90, 2, 84, 24], ⟨68, true, (24207/250000)⟩⟩, ⟨.polynomial 18, [74, 79, 11, 5, 3, 84, 22], ⟨47, true, (64153/500000)⟩⟩, ⟨.polynomial 19, [85, 4, 80, 75, 84, 74, 43], ⟨178, true, (17497/100000)⟩⟩, ⟨.polynomial 20, [94, 57, 91, 62, 93, 59, 37], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 21, [94, 11, 83, 63, 93, 58, 38], ⟨469, true, (31449/250000)⟩⟩, ⟨.polynomial 22, [93, 58, 85, 61, 92, 59, 39], ⟨567, true, (14257/125000)⟩⟩, ⟨.polynomial 23, [10, 55, 18, 97, 84, 80, 44], ⟨457, true, (116711/1000000)⟩⟩]
def state2 : List Endpoint := [⟨457, true, (116711/1000000)⟩, ⟨567, true, (14257/125000)⟩, ⟨469, true, (31449/250000)⟩, ⟨456, true, (40647/250000)⟩, ⟨178, true, (17497/100000)⟩, ⟨47, true, (64153/500000)⟩, ⟨68, true, (24207/250000)⟩, ⟨256, true, (20507/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 49, 17, 71, 9, 50, 28], ⟨467, true, (20223/200000)⟩⟩, ⟨.polynomial 25, [12, 86, 20], ⟨28, true, (62679/200000)⟩⟩, ⟨.polynomial 26, [20, 7, 67], ⟨34, true, (332511/1000000)⟩⟩, ⟨.polynomial 27, [100, 98, 6], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 28, [101, 95, 19], ⟨14, true, (345429/1000000)⟩⟩, ⟨.polynomial 29, [102, 91, 7], ⟨49, true, (77949/250000)⟩⟩, ⟨.polynomial 30, [101, 93, 7], ⟨57, true, (37507/125000)⟩⟩, ⟨.polynomial 31, [19, 82, 68], ⟨123, true, (297043/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (297043/1000000)⟩, ⟨57, true, (37507/125000)⟩, ⟨49, true, (77949/250000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (332511/1000000)⟩, ⟨28, true, (62679/200000)⟩, ⟨467, true, (20223/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 84, 8], ⟨245, true, (302711/1000000)⟩⟩, ⟨.polynomial 33, [88, 80, 8], ⟨246, true, (57423/200000)⟩⟩, ⟨.polynomial 34, [72, 69, 11], ⟨356, true, (37507/125000)⟩⟩, ⟨.polynomial 35, [91, 38], ⟨249, true, (303527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [60, 91, 17, 23, 104, 20, 67], ⟨579, true, (46941/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [60, 20, 108, 116, 61, 45], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [61, 21, 109, 117, 24, 23, 70], ⟨468, true, (95779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 22, 110, 118, 103, 87, 67], ⟨169, true, (118069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (118069/1000000)⟩, ⟨468, true, (95779/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨579, true, (46941/500000)⟩, ⟨249, true, (303527/1000000)⟩, ⟨356, true, (37507/125000)⟩, ⟨246, true, (57423/200000)⟩, ⟨245, true, (302711/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [61, 35, 101, 27, 62, 51], ⟨17, false, (561939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [62, 36, 102, 28, 121, 45], ⟨127, false, (21177/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [63, 37, 103, 29, 14, 9, 74], ⟨457, true, (87293/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [64, 38, 104, 30, 14, 99, 36], ⟨147, true, (249893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [65, 39, 105, 31, 117, 10, 5], ⟨467, true, (62837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [66, 40, 106, 32, 15, 9, 75], ⟨479, true, (5249/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [66, 91, 108, 125, 18, 13, 77], ⟨456, true, (8409/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 92, 109, 126, 16, 99, 10], ⟨567, true, (126597/1000000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (126597/1000000)⟩, ⟨456, true, (8409/50000)⟩, ⟨479, true, (5249/31250)⟩, ⟨467, true, (62837/500000)⟩, ⟨147, true, (249893/1000000)⟩, ⟨457, true, (87293/500000)⟩, ⟨127, false, (21177/40000)⟩, ⟨17, false, (561939/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨567, true, (126597/1000000)⟩, ⟨456, true, (8409/50000)⟩, ⟨479, true, (5249/31250)⟩, ⟨467, true, (62837/500000)⟩, ⟨147, true, (249893/1000000)⟩, ⟨457, true, (87293/500000)⟩, ⟨127, false, (21177/40000)⟩, ⟨17, false, (561939/1000000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨249, true, (303527/1000000)⟩, ⟨356, true, (37507/125000)⟩, ⟨123, true, (297043/1000000)⟩, ⟨57, true, (37507/125000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (332511/1000000)⟩, ⟨28, true, (62679/200000)⟩, ⟨178, true, (17497/100000)⟩, ⟨47, true, (64153/500000)⟩, ⟨68, true, (24207/250000)⟩, ⟨259, true, (19549/200000)⟩, ⟨248, true, (10839/100000)⟩, ⟨48, true, (19549/200000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨37, true, (22241/200000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 16, 17, 19, 20, 21, 22, 28, 29, 30, 32, 33, 34, 37, 39, 40, 42, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 97, 98, 99, 100, 103, 104, 106, 107, 109, 110, 111, 112, 114, 115, 116, 119, 121, 125, 127, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [47, 11, 88, 28, 45, 31], ⟨368, false, (504961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [48, 66, 14, 28, 24, 68, 60], ⟨478, true, (93503/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [45, 3, 90, 91, 18, 92], ⟨36, true, (27671/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [46, 4, 91, 92, 50, 73], ⟨356, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [46, 29, 90, 93, 85, 2, 22], ⟨678, true, (51593/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [12, 59, 88, 91, 98, 17, 85], ⟨236, true, (7923/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [13, 60, 89, 92, 21, 66, 11], ⟨456, true, (16921/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [46, 72, 83, 87, 29, 74, 66], ⟨478, true, (949/10000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (949/10000)⟩, ⟨456, true, (16921/100000)⟩, ⟨236, true, (7923/62500)⟩, ⟨678, true, (51593/500000)⟩, ⟨356, false, (77947/125000)⟩, ⟨36, true, (27671/200000)⟩, ⟨478, true, (93503/1000000)⟩, ⟨368, false, (504961/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [46, 72, 83, 2, 29, 34, 63], ⟨569, true, (9609/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [45, 13, 83, 86, 62, 23], ⟨47, false, (721/2000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [46, 14, 84, 87, 32, 83], ⟨278, true, (54069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [20, 14, 83, 88, 90, 78, 72], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [18, 66, 84, 87, 22, 36, 14], ⟨469, true, (31867/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [19, 67, 85, 88, 86, 31], ⟨168, true, (30529/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 14, 76, 79, 104, 11], ⟨37, true, (124137/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [14, 10, 3, 77, 108, 106, 32], ⟨27, true, (13359/100000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (13359/100000)⟩, ⟨37, true, (124137/1000000)⟩, ⟨168, true, (30529/200000)⟩, ⟨469, true, (31867/200000)⟩, ⟨378, true, (60987/500000)⟩, ⟨278, true, (54069/500000)⟩, ⟨47, false, (721/2000)⟩, ⟨569, true, (9609/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [106, 61], ⟨58, true, (386517/1000000)⟩⟩, ⟨.polynomial 37, [95, 49], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 38, [21, 72], ⟨124, true, (181381/250000)⟩⟩, ⟨.polynomial 39, [73, 14], ⟨128, true, (175759/250000)⟩⟩, ⟨.polynomial 40, [4, 101, 9], ⟨28, true, (41841/125000)⟩⟩, ⟨.polynomial 41, [6, 40, 89], ⟨34, true, (345443/1000000)⟩⟩, ⟨.polynomial 42, [19, 108, 86], ⟨13, true, (64871/200000)⟩⟩, ⟨.polynomial 43, [8, 104, 11], ⟨38, true, (339111/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (339111/1000000)⟩, ⟨13, true, (64871/200000)⟩, ⟨34, true, (345443/1000000)⟩, ⟨28, true, (41841/125000)⟩, ⟨128, true, (175759/250000)⟩, ⟨124, true, (181381/250000)⟩, ⟨249, true, (24029/62500)⟩, ⟨58, true, (386517/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [113, 112, 17], ⟨45, true, (35521/100000)⟩⟩, ⟨.polynomial 45, [114, 107, 12], ⟨49, true, (69067/200000)⟩⟩, ⟨.polynomial 46, [114, 109, 26], ⟨57, true, (312597/1000000)⟩⟩, ⟨.polynomial 47, [113, 47, 13], ⟨18, true, (342473/1000000)⟩⟩, ⟨.polynomial 48, [22, 103, 92], ⟨123, true, (4887/15625)⟩⟩, ⟨.polynomial 49, [106, 105, 34], ⟨245, true, (180293/500000)⟩⟩, ⟨.polynomial 50, [105, 101, 38], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 51, [103, 20, 26], ⟨268, true, (76081/250000)⟩⟩]
def state9 : List Endpoint := [⟨268, true, (76081/250000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨245, true, (180293/500000)⟩, ⟨123, true, (4887/15625)⟩, ⟨18, true, (342473/1000000)⟩, ⟨57, true, (312597/1000000)⟩, ⟨49, true, (69067/200000)⟩, ⟨45, true, (35521/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨268, true, (76081/250000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨245, true, (180293/500000)⟩, ⟨123, true, (4887/15625)⟩, ⟨18, true, (342473/1000000)⟩, ⟨57, true, (312597/1000000)⟩, ⟨49, true, (69067/200000)⟩, ⟨45, true, (35521/100000)⟩, ⟨38, true, (339111/1000000)⟩, ⟨13, true, (64871/200000)⟩, ⟨34, true, (345443/1000000)⟩, ⟨28, true, (41841/125000)⟩, ⟨128, true, (175759/250000)⟩, ⟨124, true, (181381/250000)⟩, ⟨249, true, (24029/62500)⟩, ⟨58, true, (386517/1000000)⟩, ⟨27, true, (13359/100000)⟩, ⟨378, true, (60987/500000)⟩, ⟨47, false, (721/2000)⟩, ⟨569, true, (9609/100000)⟩, ⟨478, true, (949/10000)⟩, ⟨678, true, (51593/500000)⟩, ⟨356, false, (77947/125000)⟩, ⟨567, true, (126597/1000000)⟩, ⟨467, true, (62837/500000)⟩, ⟨147, true, (249893/1000000)⟩, ⟨127, false, (21177/40000)⟩, ⟨246, false, (597/1000)⟩, ⟨178, true, (17497/100000)⟩, ⟨248, true, (10839/100000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 27, 28, 32, 35, 36, 38, 41, 50, 54, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [64, 61, 23], ⟨356, true, (312597/1000000)⟩⟩, ⟨.polynomial 53, [63, 18, 29], ⟨138, true, (48743/125000)⟩⟩, ⟨.polynomial 54, [63, 19, 23], ⟨368, true, (3977/12500)⟩⟩, ⟨.polynomial 3, [13, 86, 88, 87, 46], ⟨36, true, (70049/500000)⟩⟩, ⟨.polynomial 4, [77, 16, 33, 74, 42], ⟨278, true, (109097/1000000)⟩⟩, ⟨.polynomial 55, [90, 71, 13, 73, 53], ⟨358, true, (1019/8000)⟩⟩, ⟨.polynomial 5, [91, 67, 2, 70, 28], ⟨37, true, (124397/1000000)⟩⟩, ⟨.polynomial 6, [20, 66, 36, 67, 46], ⟨148, true, (117189/1000000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (117189/1000000)⟩, ⟨37, true, (124397/1000000)⟩, ⟨358, true, (1019/8000)⟩, ⟨278, true, (109097/1000000)⟩, ⟨36, true, (70049/500000)⟩, ⟨368, true, (3977/12500)⟩, ⟨138, true, (48743/125000)⟩, ⟨356, true, (312597/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [10, 38, 21, 66, 45], ⟨145, true, (25101/200000)⟩⟩, ⟨.polynomial 57, [94, 68, 16, 3, 50], ⟨345, true, (15657/125000)⟩⟩, ⟨.polynomial 10, [23, 65, 11, 1, 46], ⟨149, true, (125857/1000000)⟩⟩, ⟨.polynomial 58, [24, 65, 82, 36, 37], ⟨146, true, (171343/1000000)⟩⟩, ⟨.polynomial 13, [20, 71, 27, 78, 45], ⟨48, true, (31777/250000)⟩⟩, ⟨.polynomial 14, [87, 5, 25, 79, 45], ⟨248, true, (13819/125000)⟩⟩, ⟨.polynomial 15, [28, 69, 15, 72, 45], ⟨259, true, (12061/100000)⟩⟩, ⟨.polynomial 16, [34, 103, 84, 100, 0, 11, 59], ⟨256, true, (4307/40000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (4307/40000)⟩, ⟨259, true, (12061/100000)⟩, ⟨248, true, (13819/125000)⟩, ⟨48, true, (31777/250000)⟩, ⟨146, true, (171343/1000000)⟩, ⟨149, true, (125857/1000000)⟩, ⟨345, true, (15657/125000)⟩, ⟨145, true, (25101/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [8, 102, 28, 100, 2, 97, 54], ⟨68, true, (98759/1000000)⟩⟩, ⟨.polynomial 18, [30, 93, 9, 33, 3, 97, 52], ⟨47, true, (13579/100000)⟩⟩, ⟨.polynomial 59, [8, 94, 77, 11, 84, 23, 36], ⟨358, true, (72523/500000)⟩⟩, ⟨.polynomial 60, [18, 95, 80, 34, 83, 2, 64], ⟨567, true, (129777/1000000)⟩⟩, ⟨.polynomial 61, [25, 6, 96, 22, 35, 93, 73], ⟨578, true, (7539/50000)⟩⟩, ⟨.polynomial 19, [101, 7, 97, 34, 25, 94, 74], ⟨178, true, (23581/125000)⟩⟩, ⟨.polynomial 62, [17, 31, 98, 25, 33, 84, 54], ⟨27, true, (27711/200000)⟩⟩, ⟨.polynomial 20, [30, 86, 106, 90, 107, 88, 69], ⟨456, true, (173327/1000000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (173327/1000000)⟩, ⟨27, true, (27711/200000)⟩, ⟨178, true, (23581/125000)⟩, ⟨578, true, (7539/50000)⟩, ⟨567, true, (129777/1000000)⟩, ⟨358, true, (72523/500000)⟩, ⟨47, true, (13579/100000)⟩, ⟨68, true, (98759/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [45, 27, 19, 87, 24, 86, 56], ⟨267, true, (51247/500000)⟩⟩, ⟨.polynomial 64, [28, 45, 23, 98, 99, 50, 60], ⟨347, true, (106259/1000000)⟩⟩, ⟨.polynomial 25, [3, 102, 21], ⟨28, true, (85163/250000)⟩⟩, ⟨.polynomial 26, [20, 9, 1], ⟨34, true, (183223/500000)⟩⟩, ⟨.polynomial 65, [21, 104, 45], ⟨38, true, (339371/1000000)⟩⟩, ⟨.polynomial 27, [113, 112, 5], ⟨45, true, (359327/1000000)⟩⟩, ⟨.polynomial 28, [114, 111, 18], ⟨14, true, (357343/1000000)⟩⟩, ⟨.polynomial 30, [114, 109, 11], ⟨57, true, (315777/1000000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (315777/1000000)⟩, ⟨14, true, (357343/1000000)⟩, ⟨45, true, (359327/1000000)⟩, ⟨38, true, (339371/1000000)⟩, ⟨34, true, (183223/500000)⟩, ⟨28, true, (85163/250000)⟩, ⟨347, true, (106259/1000000)⟩, ⟨267, true, (51247/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨57, true, (315777/1000000)⟩, ⟨14, true, (357343/1000000)⟩, ⟨45, true, (359327/1000000)⟩, ⟨38, true, (339371/1000000)⟩, ⟨34, true, (183223/500000)⟩, ⟨28, true, (85163/250000)⟩, ⟨347, true, (106259/1000000)⟩, ⟨267, true, (51247/500000)⟩, ⟨27, true, (27711/200000)⟩, ⟨178, true, (23581/125000)⟩, ⟨578, true, (7539/50000)⟩, ⟨567, true, (129777/1000000)⟩, ⟨358, true, (72523/500000)⟩, ⟨47, true, (13579/100000)⟩, ⟨68, true, (98759/1000000)⟩, ⟨256, true, (4307/40000)⟩, ⟨259, true, (12061/100000)⟩, ⟨248, true, (13819/125000)⟩, ⟨48, true, (31777/250000)⟩, ⟨146, true, (171343/1000000)⟩, ⟨149, true, (125857/1000000)⟩, ⟨345, true, (15657/125000)⟩, ⟨145, true, (25101/200000)⟩, ⟨148, true, (117189/1000000)⟩, ⟨37, true, (124397/1000000)⟩, ⟨278, true, (109097/1000000)⟩, ⟨36, true, (70049/500000)⟩, ⟨368, true, (3977/12500)⟩, ⟨129, true, (304069/1000000)⟩, ⟨245, true, (180293/500000)⟩, ⟨123, true, (4887/15625)⟩, ⟨49, true, (69067/200000)⟩, ⟨128, true, (175759/250000)⟩, ⟨124, true, (181381/250000)⟩, ⟨249, true, (24029/62500)⟩, ⟨58, true, (386517/1000000)⟩, ⟨467, true, (62837/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 34, 35, 38, 44, 45, 46, 47, 56, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [73, 7, 36], ⟨246, true, (20073/62500)⟩⟩, ⟨.polynomial 66, [72, 8, 60], ⟨127, true, (144247/500000)⟩⟩, ⟨.polynomial 67, [8, 67, 38], ⟨346, true, (324933/1000000)⟩⟩, ⟨.polynomial 34, [71, 68, 14], ⟨356, true, (315777/1000000)⟩⟩, ⟨.polynomial 68, [2, 45], ⟨279, true, (5047/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [63, 78, 18, 13, 8, 79, 74], ⟨378, true, (63103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [64, 79, 19, 14, 88, 22, 69], ⟨579, true, (98433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 22, 90, 93, 86, 35, 67], ⟨169, true, (15181/125000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (15181/125000)⟩, ⟨579, true, (98433/1000000)⟩, ⟨378, true, (63103/500000)⟩, ⟨279, true, (5047/40000)⟩, ⟨356, true, (315777/1000000)⟩, ⟨346, true, (324933/1000000)⟩, ⟨127, true, (144247/500000)⟩, ⟨246, true, (20073/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [63, 33, 84, 16, 64, 55], ⟨17, false, (34631/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [64, 34, 85, 17, 11, 38, 73], ⟨457, true, (188901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [65, 35, 86, 18, 11, 43, 33], ⟨147, true, (132177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [66, 36, 87, 19, 42, 45, 73], ⟨479, true, (38027/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [66, 82, 89, 98, 14, 41, 75], ⟨456, true, (179267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 83, 90, 99, 13, 85, 6], ⟨567, true, (129873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [67, 10, 97, 40, 66, 54], ⟨368, false, (63071/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 11, 98, 41, 33, 84, 79], ⟨468, true, (13161/125000)⟩⟩]
def state15 : List Endpoint := [⟨468, true, (13161/125000)⟩, ⟨368, false, (63071/125000)⟩, ⟨567, true, (129873/1000000)⟩, ⟨456, true, (179267/1000000)⟩, ⟨479, true, (38027/200000)⟩, ⟨147, true, (132177/500000)⟩, ⟨457, true, (188901/1000000)⟩, ⟨17, false, (34631/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 84, 16, 40, 34, 85, 80], ⟨478, true, (96619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [69, 11, 93, 41, 101, 14, 1], ⟨467, true, (66699/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 5, 101, 102, 22, 103], ⟨36, true, (142929/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 6, 102, 103, 72, 40], ⟨356, false, (31167/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [69, 39, 101, 104, 96, 3, 29], ⟨678, true, (5263/50000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [12, 80, 99, 102, 109, 51, 96], ⟨236, true, (64943/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [13, 81, 100, 103, 57, 83, 32], ⟨568, true, (201027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [68, 42, 94, 22, 65, 46], ⟨168, false, (430289/1000000)⟩⟩]
def state16 : List Endpoint := [⟨168, false, (430289/1000000)⟩, ⟨568, true, (201027/1000000)⟩, ⟨236, true, (64943/500000)⟩, ⟨678, true, (5263/50000)⟩, ⟨356, false, (31167/50000)⟩, ⟨36, true, (142929/1000000)⟩, ⟨467, true, (66699/500000)⟩, ⟨478, true, (96619/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [69, 13, 22, 97, 82, 25], ⟨47, false, (175881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 14, 23, 98, 70], ⟨127, false, (519141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [71, 15, 24, 99, 43, 58], ⟨278, true, (110983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 16, 25, 100, 43, 90, 87], ⟨579, true, (101327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [65, 10, 35, 101, 102, 97, 55], ⟨378, true, (5123/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,9, false⟩, [3, 88, 36, 100, 63, 49, 17], ⟨469, true, (183699/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [4, 89, 37, 101, 46, 90, 2], ⟨569, true, (99437/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [5, 90, 38, 102, 63, 40], ⟨168, true, (79869/500000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (79869/500000)⟩, ⟨569, true, (99437/1000000)⟩, ⟨469, true, (183699/1000000)⟩, ⟨378, true, (5123/40000)⟩, ⟨579, true, (101327/1000000)⟩, ⟨278, true, (110983/1000000)⟩, ⟨127, false, (519141/1000000)⟩, ⟨47, false, (175881/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨168, true, (79869/500000)⟩, ⟨569, true, (99437/1000000)⟩, ⟨469, true, (183699/1000000)⟩, ⟨378, true, (5123/40000)⟩, ⟨278, true, (110983/1000000)⟩, ⟨127, false, (519141/1000000)⟩, ⟨47, false, (175881/500000)⟩, ⟨168, false, (430289/1000000)⟩, ⟨568, true, (201027/1000000)⟩, ⟨236, true, (64943/500000)⟩, ⟨678, true, (5263/50000)⟩, ⟨356, false, (31167/50000)⟩, ⟨36, true, (142929/1000000)⟩, ⟨467, true, (66699/500000)⟩, ⟨478, true, (96619/1000000)⟩, ⟨468, true, (13161/125000)⟩, ⟨368, false, (63071/125000)⟩, ⟨567, true, (129873/1000000)⟩, ⟨456, true, (179267/1000000)⟩, ⟨479, true, (38027/200000)⟩, ⟨147, true, (132177/500000)⟩, ⟨457, true, (188901/1000000)⟩, ⟨169, true, (15181/125000)⟩, ⟨279, true, (5047/40000)⟩, ⟨127, true, (144247/500000)⟩, ⟨28, true, (85163/250000)⟩, ⟨347, true, (106259/1000000)⟩, ⟨267, true, (51247/500000)⟩, ⟨178, true, (23581/125000)⟩, ⟨358, true, (72523/500000)⟩, ⟨47, true, (13579/100000)⟩, ⟨68, true, (98759/1000000)⟩, ⟨248, true, (13819/125000)⟩, ⟨149, true, (125857/1000000)⟩, ⟨145, true, (25101/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 30, 37, 38, 39, 41, 44, 45, 46, 49, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [11, 17, 63, 66, 82, 12], ⟨37, true, (62433/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [17, 11, 4, 64, 86, 84, 26], ⟨27, true, (69323/500000)⟩⟩, ⟨.polynomial 38, [15, 59], ⟨124, true, (11457/15625)⟩⟩, ⟨.polynomial 39, [60, 13], ⟨128, true, (70511/100000)⟩⟩, ⟨.polynomial 40, [2, 78, 8], ⟨28, true, (342629/1000000)⟩⟩, ⟨.polynomial 41, [4, 35, 31], ⟨34, true, (73383/200000)⟩⟩, ⟨.polynomial 42, [18, 85, 71], ⟨13, true, (328929/1000000)⟩⟩, ⟨.polynomial 43, [6, 81, 10], ⟨38, true, (345941/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (345941/1000000)⟩, ⟨13, true, (328929/1000000)⟩, ⟨34, true, (73383/200000)⟩, ⟨28, true, (342629/1000000)⟩, ⟨128, true, (70511/100000)⟩, ⟨124, true, (11457/15625)⟩, ⟨27, true, (69323/500000)⟩, ⟨37, true, (62433/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [89, 88, 26], ⟨45, true, (365267/1000000)⟩⟩, ⟨.polynomial 45, [90, 84, 11], ⟨49, true, (369699/1000000)⟩⟩, ⟨.polynomial 46, [90, 86, 27], ⟨57, true, (315873/1000000)⟩⟩, ⟨.polynomial 69, [91, 42, 19], ⟨58, true, (196393/500000)⟩⟩, ⟨.polynomial 47, [91, 43, 12], ⟨18, true, (351497/1000000)⟩⟩, ⟨.polynomial 48, [22, 82, 78], ⟨123, true, (157943/500000)⟩⟩, ⟨.polynomial 49, [85, 84, 35], ⟨245, true, (374901/1000000)⟩⟩, ⟨.polynomial 70, [86, 38, 34], ⟨249, true, (40931/100000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (40931/100000)⟩, ⟨245, true, (374901/1000000)⟩, ⟨123, true, (157943/500000)⟩, ⟨18, true, (351497/1000000)⟩, ⟨58, true, (196393/500000)⟩, ⟨57, true, (315873/1000000)⟩, ⟨49, true, (369699/1000000)⟩, ⟨45, true, (365267/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [85, 84, 38], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 51, [44, 21, 27], ⟨268, true, (318737/1000000)⟩⟩, ⟨.polynomial 52, [84, 81, 35], ⟨356, true, (315873/1000000)⟩⟩, ⟨.polynomial 53, [83, 22, 47], ⟨138, true, (409723/1000000)⟩⟩, ⟨.polynomial 54, [83, 23, 30], ⟨368, true, (65267/200000)⟩⟩, ⟨.polynomial 3, [15, 101, 103, 102, 69], ⟨36, true, (8937/62500)⟩⟩, ⟨.polynomial 4, [93, 18, 54, 46, 65], ⟨278, true, (111203/1000000)⟩⟩, ⟨.polynomial 5, [105, 86, 1, 89, 34], ⟨37, true, (31219/250000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (31219/250000)⟩, ⟨278, true, (111203/1000000)⟩, ⟨36, true, (8937/62500)⟩, ⟨368, true, (65267/200000)⟩, ⟨138, true, (409723/1000000)⟩, ⟨356, true, (315873/1000000)⟩, ⟨268, true, (318737/1000000)⟩, ⟨129, true, (38431/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [21, 86, 56, 58, 68], ⟨148, true, (118937/1000000)⟩⟩, ⟨.polynomial 56, [10, 58, 22, 86, 67], ⟨145, true, (131633/1000000)⟩⟩, ⟨.polynomial 57, [108, 88, 17, 55, 72], ⟨345, true, (67041/500000)⟩⟩, ⟨.polynomial 10, [24, 85, 10, 1, 68], ⟨149, true, (129463/1000000)⟩⟩, ⟨.polynomial 58, [25, 85, 97, 48, 33], ⟨146, true, (22339/125000)⟩⟩, ⟨.polynomial 11, [98, 8, 11, 94, 36], ⟨236, true, (139421/1000000)⟩⟩, ⟨.polynomial 13, [22, 92, 18, 97, 68], ⟨48, true, (129403/1000000)⟩⟩, ⟨.polynomial 14, [103, 6, 27, 98, 68], ⟨248, true, (111067/1000000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (111067/1000000)⟩, ⟨48, true, (129403/1000000)⟩, ⟨236, true, (139421/1000000)⟩, ⟨146, true, (22339/125000)⟩, ⟨149, true, (129463/1000000)⟩, ⟨345, true, (67041/500000)⟩, ⟨145, true, (131633/1000000)⟩, ⟨148, true, (118937/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [16, 90, 15, 93, 68], ⟨259, true, (25111/200000)⟩⟩, ⟨.polynomial 16, [34, 118, 101, 115, 0, 11, 82], ⟨256, true, (21861/200000)⟩⟩, ⟨.polynomial 17, [9, 117, 30, 115, 2, 113, 77], ⟨68, true, (99219/1000000)⟩⟩, ⟨.polynomial 18, [32, 109, 10, 33, 3, 113, 75], ⟨47, true, (34453/250000)⟩⟩, ⟨.polynomial 59, [9, 110, 98, 12, 103, 25, 42], ⟨358, true, (6079/40000)⟩⟩, ⟨.polynomial 60, [18, 111, 100, 25, 103, 2, 87], ⟨567, true, (32851/250000)⟩⟩, ⟨.polynomial 61, [27, 6, 112, 23, 26, 109, 94], ⟨578, true, (30863/200000)⟩⟩, ⟨.polynomial 19, [117, 7, 113, 36, 26, 110, 95], ⟨178, true, (95557/500000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (95557/500000)⟩, ⟨578, true, (30863/200000)⟩, ⟨567, true, (32851/250000)⟩, ⟨358, true, (6079/40000)⟩, ⟨47, true, (34453/250000)⟩, ⟨68, true, (99219/1000000)⟩, ⟨256, true, (21861/200000)⟩, ⟨259, true, (25111/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨178, true, (95557/500000)⟩, ⟨578, true, (30863/200000)⟩, ⟨567, true, (32851/250000)⟩, ⟨358, true, (6079/40000)⟩, ⟨47, true, (34453/250000)⟩, ⟨256, true, (21861/200000)⟩, ⟨259, true, (25111/200000)⟩, ⟨248, true, (111067/1000000)⟩, ⟨48, true, (129403/1000000)⟩, ⟨236, true, (139421/1000000)⟩, ⟨146, true, (22339/125000)⟩, ⟨149, true, (129463/1000000)⟩, ⟨345, true, (67041/500000)⟩, ⟨145, true, (131633/1000000)⟩, ⟨148, true, (118937/1000000)⟩, ⟨37, true, (31219/250000)⟩, ⟨278, true, (111203/1000000)⟩, ⟨36, true, (8937/62500)⟩, ⟨368, true, (65267/200000)⟩, ⟨138, true, (409723/1000000)⟩, ⟨268, true, (318737/1000000)⟩, ⟨129, true, (38431/125000)⟩, ⟨249, true, (40931/100000)⟩, ⟨245, true, (374901/1000000)⟩, ⟨123, true, (157943/500000)⟩, ⟨49, true, (369699/1000000)⟩, ⟨45, true, (365267/1000000)⟩, ⟨13, true, (328929/1000000)⟩, ⟨28, true, (342629/1000000)⟩, ⟨128, true, (70511/100000)⟩, ⟨124, true, (11457/15625)⟩, ⟨568, true, (201027/1000000)⟩, ⟨678, true, (5263/50000)⟩, ⟨467, true, (66699/500000)⟩, ⟨478, true, (96619/1000000)⟩, ⟨468, true, (13161/125000)⟩, ⟨147, true, (132177/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 30, 31, 33, 35, 36, 37, 48, 50, 53, 54, 55, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [83, 29, 35, 86, 8, 71, 45], ⟨68, true, (99717/1000000)⟩⟩, ⟨.polynomial 62, [17, 28, 77, 25, 29, 67, 40], ⟨27, true, (141767/1000000)⟩⟩, ⟨.polynomial 63, [34, 26, 18, 69, 22, 68, 41], ⟨267, true, (106137/1000000)⟩⟩, ⟨.polynomial 64, [27, 37, 22, 76, 77, 39, 45], ⟨347, true, (27763/250000)⟩⟩, ⟨.polynomial 26, [19, 8, 0], ⟨34, true, (18687/50000)⟩⟩, ⟨.polynomial 28, [88, 86, 15], ⟨14, true, (45589/125000)⟩⟩, ⟨.polynomial 30, [88, 84, 8], ⟨57, true, (79351/250000)⟩⟩, ⟨.polynomial 72, [89, 6, 38], ⟨58, true, (24609/62500)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (24609/62500)⟩, ⟨57, true, (79351/250000)⟩, ⟨14, true, (45589/125000)⟩, ⟨34, true, (18687/50000)⟩, ⟨347, true, (27763/250000)⟩, ⟨267, true, (106137/1000000)⟩, ⟨27, true, (141767/1000000)⟩, ⟨68, true, (99717/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [17, 79, 75], ⟨123, true, (325421/1000000)⟩⟩, ⟨.polynomial 33, [82, 6, 42], ⟨246, true, (66507/200000)⟩⟩, ⟨.polynomial 66, [81, 7, 69], ⟨127, true, (292137/1000000)⟩⟩, ⟨.polynomial 34, [79, 76, 13], ⟨356, true, (79351/250000)⟩⟩, ⟨.polynomial 68, [1, 53], ⟨279, true, (15971/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 18, 95, 98, 92, 34, 73], ⟨169, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [69, 30, 90, 12, 70, 61], ⟨17, false, (551277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [70, 31, 91, 13, 41, 38, 79], ⟨457, true, (193439/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (193439/1000000)⟩, ⟨17, false, (551277/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨279, true, (15971/125000)⟩, ⟨356, true, (79351/250000)⟩, ⟨127, true, (292137/1000000)⟩, ⟨246, true, (66507/200000)⟩, ⟨123, true, (325421/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [71, 32, 92, 14, 10, 46, 30], ⟨147, true, (2691/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [72, 33, 93, 15, 100, 7, 52], ⟨467, true, (67851/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [73, 34, 94, 16, 43, 40, 80], ⟨479, true, (40001/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [73, 89, 96, 104, 45, 42, 82], ⟨456, true, (9127/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 8, 102, 37, 28, 89, 84], ⟨468, true, (53091/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 89, 14, 36, 29, 90, 85], ⟨478, true, (48431/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [72, 2, 104, 105, 17, 106], ⟨36, true, (17989/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [73, 3, 105, 106, 76, 35], ⟨356, false, (12443/20000)⟩⟩]
def state25 : List Endpoint := [⟨356, false, (12443/20000)⟩, ⟨36, true, (17989/125000)⟩, ⟨478, true, (48431/500000)⟩, ⟨468, true, (53091/500000)⟩, ⟨456, true, (9127/50000)⟩, ⟨479, true, (40001/200000)⟩, ⟨467, true, (67851/500000)⟩, ⟨147, true, (2691/10000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [73, 34, 105, 107, 100, 2, 24], ⟨678, true, (52797/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [10, 84, 103, 106, 17, 86, 26], ⟨568, true, (102423/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [71, 36, 97, 16, 68, 40], ⟨168, false, (419219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [72, 10, 16, 100, 85, 21], ⟨47, false, (348113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 11, 17, 101, 73], ⟨127, false, (102879/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [74, 12, 18, 102, 36, 58], ⟨278, true, (55917/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 13, 19, 103, 36, 93, 90], ⟨579, true, (51497/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [68, 13, 28, 104, 105, 100, 49], ⟨378, true, (32337/250000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (32337/250000)⟩, ⟨579, true, (51497/500000)⟩, ⟨278, true, (55917/500000)⟩, ⟨127, false, (102879/200000)⟩, ⟨47, false, (348113/1000000)⟩, ⟨168, false, (419219/1000000)⟩, ⟨568, true, (102423/500000)⟩, ⟨678, true, (52797/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨378, true, (32337/250000)⟩, ⟨579, true, (51497/500000)⟩, ⟨278, true, (55917/500000)⟩, ⟨127, false, (102879/200000)⟩, ⟨47, false, (348113/1000000)⟩, ⟨168, false, (419219/1000000)⟩, ⟨568, true, (102423/500000)⟩, ⟨678, true, (52797/500000)⟩, ⟨356, false, (12443/20000)⟩, ⟨36, true, (17989/125000)⟩, ⟨478, true, (48431/500000)⟩, ⟨468, true, (53091/500000)⟩, ⟨479, true, (40001/200000)⟩, ⟨467, true, (67851/500000)⟩, ⟨147, true, (2691/10000)⟩, ⟨457, true, (193439/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨279, true, (15971/125000)⟩, ⟨356, true, (79351/250000)⟩, ⟨127, true, (292137/1000000)⟩, ⟨123, true, (325421/1000000)⟩, ⟨57, true, (79351/250000)⟩, ⟨347, true, (27763/250000)⟩, ⟨267, true, (106137/1000000)⟩, ⟨27, true, (141767/1000000)⟩, ⟨68, true, (99717/1000000)⟩, ⟨178, true, (95557/500000)⟩, ⟨567, true, (32851/250000)⟩, ⟨358, true, (6079/40000)⟩, ⟨47, true, (34453/250000)⟩, ⟨259, true, (25111/200000)⟩, ⟨248, true, (111067/1000000)⟩, ⟨149, true, (129463/1000000)⟩, ⟨145, true, (131633/1000000)⟩, ⟨245, true, (374901/1000000)⟩, ⟨128, true, (70511/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 43, 45, 55, 61, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [3, 56, 23, 67, 34, 33, 15], ⟨456, true, (46697/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [4, 57, 24, 68, 31, 58, 2], ⟨569, true, (25173/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [5, 58, 25, 69, 37, 28], ⟨168, true, (10127/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [11, 30, 64, 67, 82, 12], ⟨37, true, (31313/250000)⟩⟩, ⟨.polynomial 38, [17, 60], ⟨124, true, (11493/15625)⟩⟩, ⟨.polynomial 39, [61, 12], ⟨128, true, (176361/250000)⟩⟩, ⟨.polynomial 40, [30, 78, 8], ⟨28, true, (346601/1000000)⟩⟩, ⟨.polynomial 41, [3, 36, 29], ⟨34, true, (93529/250000)⟩⟩]
def state27 : List Endpoint := [⟨34, true, (93529/250000)⟩, ⟨28, true, (346601/1000000)⟩, ⟨128, true, (176361/250000)⟩, ⟨124, true, (11493/15625)⟩, ⟨37, true, (31313/250000)⟩, ⟨168, true, (10127/62500)⟩, ⟨569, true, (25173/250000)⟩, ⟨456, true, (46697/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [17, 84, 71], ⟨13, true, (41239/125000)⟩⟩, ⟨.polynomial 43, [5, 81, 9], ⟨38, true, (869/2500)⟩⟩, ⟨.polynomial 44, [88, 87, 9], ⟨45, true, (93197/250000)⟩⟩, ⟨.polynomial 69, [88, 36, 17], ⟨58, true, (397563/1000000)⟩⟩, ⟨.polynomial 47, [88, 37, 9], ⟨18, true, (354749/1000000)⟩⟩, ⟨.polynomial 49, [82, 81, 28], ⟨245, true, (379439/1000000)⟩⟩, ⟨.polynomial 70, [83, 31, 26], ⟨249, true, (420773/1000000)⟩⟩, ⟨.polynomial 50, [82, 81, 31], ⟨129, true, (307903/1000000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (307903/1000000)⟩, ⟨249, true, (420773/1000000)⟩, ⟨245, true, (379439/1000000)⟩, ⟨18, true, (354749/1000000)⟩, ⟨58, true, (397563/1000000)⟩, ⟨45, true, (93197/250000)⟩, ⟨38, true, (869/2500)⟩, ⟨13, true, (41239/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [39, 18, 23], ⟨268, true, (64713/200000)⟩⟩, ⟨.polynomial 53, [79, 17, 43], ⟨138, true, (206731/500000)⟩⟩, ⟨.polynomial 54, [79, 18, 25], ⟨368, true, (163971/500000)⟩⟩, ⟨.polynomial 3, [11, 96, 98, 97, 67], ⟨36, true, (143963/1000000)⟩⟩, ⟨.polynomial 4, [89, 14, 51, 39, 63], ⟨278, true, (111869/1000000)⟩⟩, ⟨.polynomial 5, [100, 82, 1, 85, 29], ⟨37, true, (6263/50000)⟩⟩, ⟨.polynomial 6, [17, 82, 53, 55, 66], ⟨148, true, (15041/125000)⟩⟩, ⟨.polynomial 56, [9, 55, 18, 82, 65], ⟨145, true, (13409/100000)⟩⟩]
def state29 : List Endpoint := [⟨145, true, (13409/100000)⟩, ⟨148, true, (15041/125000)⟩, ⟨37, true, (6263/50000)⟩, ⟨278, true, (111869/1000000)⟩, ⟨36, true, (143963/1000000)⟩, ⟨368, true, (163971/500000)⟩, ⟨138, true, (206731/500000)⟩, ⟨268, true, (64713/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [103, 84, 13, 52, 70], ⟨345, true, (69137/500000)⟩⟩, ⟨.polynomial 10, [20, 82, 9, 1, 66], ⟨149, true, (130691/1000000)⟩⟩, ⟨.polynomial 58, [21, 82, 93, 40, 29], ⟨146, true, (36327/200000)⟩⟩, ⟨.polynomial 11, [94, 8, 10, 90, 32], ⟨236, true, (144531/1000000)⟩⟩, ⟨.polynomial 13, [18, 88, 16, 93, 67], ⟨48, true, (13053/100000)⟩⟩, ⟨.polynomial 14, [99, 6, 23, 94, 67], ⟨248, true, (111299/1000000)⟩⟩, ⟨.polynomial 15, [15, 87, 14, 89, 67], ⟨259, true, (63821/500000)⟩⟩, ⟨.polynomial 16, [29, 113, 97, 110, 0, 11, 80], ⟨256, true, (109947/1000000)⟩⟩]
def state30 : List Endpoint := [⟨256, true, (109947/1000000)⟩, ⟨259, true, (63821/500000)⟩, ⟨248, true, (111299/1000000)⟩, ⟨48, true, (13053/100000)⟩, ⟨236, true, (144531/1000000)⟩, ⟨146, true, (36327/200000)⟩, ⟨149, true, (130691/1000000)⟩, ⟨345, true, (69137/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨256, true, (109947/1000000)⟩, ⟨248, true, (111299/1000000)⟩, ⟨48, true, (13053/100000)⟩, ⟨236, true, (144531/1000000)⟩, ⟨146, true, (36327/200000)⟩, ⟨149, true, (130691/1000000)⟩, ⟨345, true, (69137/500000)⟩, ⟨145, true, (13409/100000)⟩, ⟨148, true, (15041/125000)⟩, ⟨37, true, (6263/50000)⟩, ⟨278, true, (111869/1000000)⟩, ⟨36, true, (143963/1000000)⟩, ⟨368, true, (163971/500000)⟩, ⟨138, true, (206731/500000)⟩, ⟨268, true, (64713/200000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨245, true, (379439/1000000)⟩, ⟨18, true, (354749/1000000)⟩, ⟨58, true, (397563/1000000)⟩, ⟨45, true, (93197/250000)⟩, ⟨13, true, (41239/125000)⟩, ⟨28, true, (346601/1000000)⟩, ⟨128, true, (176361/250000)⟩, ⟨124, true, (11493/15625)⟩, ⟨456, true, (46697/250000)⟩, ⟨47, false, (348113/1000000)⟩, ⟨568, true, (102423/500000)⟩, ⟨678, true, (52797/500000)⟩, ⟨478, true, (48431/500000)⟩, ⟨468, true, (53091/500000)⟩, ⟨467, true, (67851/500000)⟩, ⟨147, true, (2691/10000)⟩, ⟨356, true, (79351/250000)⟩, ⟨123, true, (325421/1000000)⟩, ⟨57, true, (79351/250000)⟩, ⟨27, true, (141767/1000000)⟩, ⟨68, true, (99717/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 31, 36, 38, 39, 42, 43, 45, 46, 50, 52, 53, 56, 57, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [23, 71, 8, 35, 1, 74, 40], ⟨47, true, (138821/1000000)⟩⟩, ⟨.polynomial 59, [7, 72, 60, 10, 65, 35, 26], ⟨358, true, (97/625)⟩⟩, ⟨.polynomial 60, [34, 73, 62, 20, 65, 38, 51], ⟨567, true, (132511/1000000)⟩⟩, ⟨.polynomial 61, [37, 4, 74, 19, 21, 71, 57], ⟨578, true, (38981/250000)⟩⟩, ⟨.polynomial 19, [78, 5, 75, 27, 21, 72, 58], ⟨178, true, (191957/1000000)⟩⟩, ⟨.polynomial 71, [82, 27, 34, 85, 7, 71, 48], ⟨68, true, (99967/1000000)⟩⟩, ⟨.polynomial 62, [16, 26, 77, 39, 27, 67, 44], ⟨27, true, (28813/200000)⟩⟩, ⟨.polynomial 63, [34, 40, 17, 69, 21, 68, 45], ⟨267, true, (108489/1000000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (108489/1000000)⟩, ⟨27, true, (28813/200000)⟩, ⟨68, true, (99967/1000000)⟩, ⟨178, true, (191957/1000000)⟩, ⟨578, true, (38981/250000)⟩, ⟨567, true, (132511/1000000)⟩, ⟨358, true, (97/625)⟩, ⟨47, true, (138821/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [41, 36, 21, 76, 77, 39, 48], ⟨347, true, (3537/31250)⟩⟩, ⟨.polynomial 26, [18, 8, 0], ⟨34, true, (75453/200000)⟩⟩, ⟨.polynomial 28, [87, 85, 14], ⟨14, true, (73527/200000)⟩⟩, ⟨.polynomial 30, [87, 83, 8], ⟨57, true, (318511/1000000)⟩⟩, ⟨.polynomial 72, [88, 6, 38], ⟨58, true, (397813/1000000)⟩⟩, ⟨.polynomial 31, [16, 79, 75], ⟨123, true, (330531/1000000)⟩⟩, ⟨.polynomial 33, [82, 6, 44], ⟨246, true, (337191/1000000)⟩⟩, ⟨.polynomial 66, [81, 7, 70], ⟨127, true, (294489/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (294489/1000000)⟩, ⟨246, true, (337191/1000000)⟩, ⟨123, true, (330531/1000000)⟩, ⟨58, true, (397813/1000000)⟩, ⟨57, true, (318511/1000000)⟩, ⟨14, true, (73527/200000)⟩, ⟨34, true, (75453/200000)⟩, ⟨347, true, (3537/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 73, [8, 26, 43], ⟨268, true, (5093/15625)⟩⟩, ⟨.polynomial 34, [80, 77, 14], ⟨356, true, (318511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [71, 18, 94, 97, 91, 33, 74], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [70, 29, 90, 12, 71, 64], ⟨17, false, (110077/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [71, 30, 91, 13, 39, 36, 79], ⟨457, true, (24501/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [72, 31, 92, 14, 10, 44, 29], ⟨147, true, (135619/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [73, 32, 93, 15, 99, 7, 51], ⟨467, true, (136751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 5, 99, 34, 25, 87, 82], ⟨468, true, (53319/500000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (53319/500000)⟩, ⟨467, true, (136751/1000000)⟩, ⟨147, true, (135619/500000)⟩, ⟨457, true, (24501/125000)⟩, ⟨17, false, (110077/200000)⟩, ⟨169, true, (24393/200000)⟩, ⟨356, true, (318511/1000000)⟩, ⟨268, true, (5093/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 87, 12, 33, 26, 88, 83], ⟨478, true, (48491/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [73, 49, 101, 102, 15, 103], ⟨36, true, (144387/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [74, 50, 102, 103, 76, 32], ⟨356, false, (124317/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [74, 31, 102, 104, 98, 2, 22], ⟨678, true, (105713/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [8, 83, 100, 103, 15, 85, 24], ⟨568, true, (5167/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [72, 33, 95, 14, 69, 37], ⟨168, false, (103653/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [73, 8, 14, 98, 84, 19], ⟨47, false, (345951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [74, 9, 15, 99, 74], ⟨127, false, (512257/1000000)⟩⟩]
def state34 : List Endpoint := [⟨127, false, (512257/1000000)⟩, ⟨47, false, (345951/1000000)⟩, ⟨168, false, (103653/250000)⟩, ⟨568, true, (5167/25000)⟩, ⟨678, true, (105713/1000000)⟩, ⟨356, false, (124317/200000)⟩, ⟨36, true, (144387/1000000)⟩, ⟨478, true, (48491/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨127, false, (512257/1000000)⟩, ⟨47, false, (345951/1000000)⟩, ⟨168, false, (103653/250000)⟩, ⟨568, true, (5167/25000)⟩, ⟨678, true, (105713/1000000)⟩, ⟨356, false, (124317/200000)⟩, ⟨36, true, (144387/1000000)⟩, ⟨478, true, (48491/500000)⟩, ⟨468, true, (53319/500000)⟩, ⟨467, true, (136751/1000000)⟩, ⟨147, true, (135619/500000)⟩, ⟨457, true, (24501/125000)⟩, ⟨169, true, (24393/200000)⟩, ⟨356, true, (318511/1000000)⟩, ⟨268, true, (5093/15625)⟩, ⟨127, true, (294489/1000000)⟩, ⟨123, true, (330531/1000000)⟩, ⟨57, true, (318511/1000000)⟩, ⟨347, true, (3537/31250)⟩, ⟨267, true, (108489/1000000)⟩, ⟨27, true, (28813/200000)⟩, ⟨68, true, (99967/1000000)⟩, ⟨178, true, (191957/1000000)⟩, ⟨567, true, (132511/1000000)⟩, ⟨358, true, (97/625)⟩, ⟨47, true, (138821/1000000)⟩, ⟨248, true, (111299/1000000)⟩, ⟨149, true, (130691/1000000)⟩, ⟨145, true, (13409/100000)⟩, ⟨368, true, (163971/500000)⟩, ⟨245, true, (379439/1000000)⟩, ⟨128, true, (176361/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 23, 24, 25, 26, 27, 29, 30, 31, 33, 37, 39, 44, 48, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [38, 10, 15, 63, 26, 31], ⟨278, true, (22449/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [33, 10, 20, 64, 65, 60, 30], ⟨378, true, (129599/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 52, 21, 63, 32, 30, 13], ⟨456, true, (94937/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [3, 53, 22, 64, 34, 25], ⟨168, true, (81461/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [39, 0, 18, 65, 42, 30], ⟨246, false, (149227/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 28, 60, 63, 78, 11], ⟨37, true, (125437/1000000)⟩⟩, ⟨.polynomial 38, [15, 56], ⟨124, true, (736601/1000000)⟩⟩, ⟨.polynomial 39, [57, 11], ⟨128, true, (705563/1000000)⟩⟩]
def state35 : List Endpoint := [⟨128, true, (705563/1000000)⟩, ⟨124, true, (736601/1000000)⟩, ⟨37, true, (125437/1000000)⟩, ⟨246, false, (149227/250000)⟩, ⟨168, true, (81461/500000)⟩, ⟨456, true, (94937/500000)⟩, ⟨378, true, (129599/1000000)⟩, ⟨278, true, (22449/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [28, 74, 7], ⟨28, true, (34931/100000)⟩⟩, ⟨.polynomial 41, [3, 34, 27], ⟨34, true, (188721/500000)⟩⟩, ⟨.polynomial 42, [16, 80, 67], ⟨13, true, (330387/1000000)⟩⟩, ⟨.polynomial 43, [5, 77, 9], ⟨38, true, (87009/250000)⟩⟩, ⟨.polynomial 44, [84, 83, 9], ⟨45, true, (187937/500000)⟩⟩, ⟨.polynomial 69, [84, 34, 16], ⟨58, true, (399647/1000000)⟩⟩, ⟨.polynomial 47, [84, 35, 10], ⟨18, true, (355889/1000000)⟩⟩, ⟨.polynomial 49, [78, 77, 26], ⟨245, true, (47751/125000)⟩⟩]
def state36 : List Endpoint := [⟨245, true, (47751/125000)⟩, ⟨18, true, (355889/1000000)⟩, ⟨58, true, (399647/1000000)⟩, ⟨45, true, (187937/500000)⟩, ⟨38, true, (87009/250000)⟩, ⟨13, true, (330387/1000000)⟩, ⟨34, true, (188721/500000)⟩, ⟨28, true, (34931/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [77, 76, 28], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 51, [36, 16, 21], ⟨268, true, (326447/1000000)⟩⟩, ⟨.polynomial 53, [74, 16, 40], ⟨138, true, (103639/250000)⟩⟩, ⟨.polynomial 54, [74, 17, 23], ⟨368, true, (41039/125000)⟩⟩, ⟨.polynomial 3, [10, 91, 93, 92, 63], ⟨36, true, (144411/1000000)⟩⟩, ⟨.polynomial 4, [84, 13, 47, 36, 59], ⟨278, true, (56129/500000)⟩⟩, ⟨.polynomial 5, [95, 77, 1, 80, 27], ⟨37, true, (392/3125)⟩⟩, ⟨.polynomial 6, [16, 77, 49, 51, 62], ⟨148, true, (12091/100000)⟩⟩]
def state37 : List Endpoint := [⟨148, true, (12091/100000)⟩, ⟨37, true, (392/3125)⟩, ⟨278, true, (56129/500000)⟩, ⟨36, true, (144411/1000000)⟩, ⟨368, true, (41039/125000)⟩, ⟨138, true, (103639/250000)⟩, ⟨268, true, (326447/1000000)⟩, ⟨129, true, (61593/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [8, 51, 17, 77, 61], ⟨145, true, (33779/250000)⟩⟩, ⟨.polynomial 57, [98, 79, 12, 49, 66], ⟨345, true, (4381/31250)⟩⟩, ⟨.polynomial 10, [19, 77, 9, 1, 62], ⟨149, true, (131193/1000000)⟩⟩, ⟨.polynomial 58, [20, 77, 88, 37, 27], ⟨146, true, (45743/250000)⟩⟩, ⟨.polynomial 11, [89, 8, 10, 85, 30], ⟨236, true, (73433/500000)⟩⟩, ⟨.polynomial 13, [17, 83, 15, 88, 63], ⟨48, true, (32743/250000)⟩⟩, ⟨.polynomial 14, [94, 6, 22, 89, 63], ⟨248, true, (55697/500000)⟩⟩, ⟨.polynomial 18, [24, 97, 7, 51, 0, 100, 66], ⟨47, true, (139399/1000000)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (139399/1000000)⟩, ⟨248, true, (55697/500000)⟩, ⟨48, true, (32743/250000)⟩, ⟨236, true, (73433/500000)⟩, ⟨146, true, (45743/250000)⟩, ⟨149, true, (131193/1000000)⟩, ⟨345, true, (4381/31250)⟩, ⟨145, true, (33779/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [6, 98, 86, 9, 91, 49, 33], ⟨358, true, (157031/1000000)⟩⟩, ⟨.polynomial 60, [46, 99, 88, 19, 91, 54, 77], ⟨567, true, (133071/1000000)⟩⟩, ⟨.polynomial 61, [51, 3, 100, 18, 20, 97, 83], ⟨578, true, (78387/500000)⟩⟩, ⟨.polynomial 19, [104, 4, 101, 28, 20, 98, 84], ⟨178, true, (19229/100000)⟩⟩, ⟨.polynomial 71, [108, 28, 44, 111, 6, 97, 74], ⟨68, true, (50037/500000)⟩⟩, ⟨.polynomial 62, [15, 26, 103, 53, 28, 93, 70], ⟨27, true, (72691/500000)⟩⟩, ⟨.polynomial 63, [42, 54, 16, 95, 20, 94, 71], ⟨267, true, (109769/1000000)⟩⟩, ⟨.polynomial 64, [55, 46, 20, 102, 103, 49, 74], ⟨347, true, (114179/1000000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (114179/1000000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨27, true, (72691/500000)⟩, ⟨68, true, (50037/500000)⟩, ⟨178, true, (19229/100000)⟩, ⟨578, true, (78387/500000)⟩, ⟨567, true, (133071/1000000)⟩, ⟨358, true, (157031/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨347, true, (114179/1000000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨27, true, (72691/500000)⟩, ⟨68, true, (50037/500000)⟩, ⟨178, true, (19229/100000)⟩, ⟨578, true, (78387/500000)⟩, ⟨567, true, (133071/1000000)⟩, ⟨358, true, (157031/1000000)⟩, ⟨47, true, (139399/1000000)⟩, ⟨248, true, (55697/500000)⟩, ⟨48, true, (32743/250000)⟩, ⟨236, true, (73433/500000)⟩, ⟨146, true, (45743/250000)⟩, ⟨149, true, (131193/1000000)⟩, ⟨345, true, (4381/31250)⟩, ⟨145, true, (33779/250000)⟩, ⟨148, true, (12091/100000)⟩, ⟨37, true, (392/3125)⟩, ⟨278, true, (56129/500000)⟩, ⟨36, true, (144411/1000000)⟩, ⟨368, true, (41039/125000)⟩, ⟨129, true, (61593/200000)⟩, ⟨245, true, (47751/125000)⟩, ⟨45, true, (187937/500000)⟩, ⟨128, true, (705563/1000000)⟩, ⟨124, true, (736601/1000000)⟩, ⟨246, false, (149227/250000)⟩, ⟨456, true, (94937/500000)⟩, ⟨568, true, (5167/25000)⟩, ⟨678, true, (105713/1000000)⟩, ⟨468, true, (53319/500000)⟩, ⟨467, true, (136751/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 27, 32, 33, 35, 37, 43, 44, 48, 49, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 26, [17, 8, 0], ⟨34, true, (189509/500000)⟩⟩, ⟨.polynomial 28, [72, 70, 13], ⟨14, true, (92243/250000)⟩⟩, ⟨.polynomial 30, [72, 68, 8], ⟨57, true, (319071/1000000)⟩⟩, ⟨.polynomial 72, [73, 6, 31], ⟨58, true, (199877/500000)⟩⟩, ⟨.polynomial 31, [15, 64, 60], ⟨123, true, (166433/500000)⟩⟩, ⟨.polynomial 33, [67, 6, 36], ⟨246, true, (1061/3125)⟩⟩, ⟨.polynomial 66, [66, 7, 55], ⟨127, true, (295769/1000000)⟩⟩, ⟨.polynomial 73, [8, 25, 36], ⟨268, true, (16387/50000)⟩⟩]
def state40 : List Endpoint := [⟨268, true, (16387/50000)⟩, ⟨127, true, (295769/1000000)⟩, ⟨246, true, (1061/3125)⟩, ⟨123, true, (166433/500000)⟩, ⟨58, true, (199877/500000)⟩, ⟨57, true, (319071/1000000)⟩, ⟨14, true, (92243/250000)⟩, ⟨34, true, (189509/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [65, 62, 14], ⟨356, true, (319071/1000000)⟩⟩, ⟨.polynomial 74, [3, 47], ⟨256, true, (55259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 0, 80, 83, 77, 31, 60], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [56, 29, 76, 13, 57, 50], ⟨17, false, (109973/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [57, 30, 77, 14, 35, 34, 65], ⟨457, true, (98621/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [58, 31, 78, 15, 11, 38, 29], ⟨147, true, (272219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [59, 32, 79, 16, 85, 8, 44], ⟨467, true, (27457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 6, 85, 34, 25, 73, 68], ⟨468, true, (53411/500000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (53411/500000)⟩, ⟨467, true, (27457/200000)⟩, ⟨147, true, (272219/1000000)⟩, ⟨457, true, (98621/500000)⟩, ⟨17, false, (109973/200000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨256, true, (55259/500000)⟩, ⟨356, true, (319071/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 73, 13, 33, 26, 74, 69], ⟨478, true, (97029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [59, 44, 87, 88, 16, 89], ⟨36, true, (9039/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [60, 45, 88, 89, 62, 32], ⟨356, false, (621327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [60, 31, 88, 90, 84, 2, 23], ⟨678, true, (661/6250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [8, 69, 86, 89, 16, 71, 25], ⟨568, true, (207619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [58, 33, 81, 15, 55, 37], ⟨168, false, (2577/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [59, 8, 15, 84, 70, 20], ⟨47, false, (344801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [60, 9, 16, 85, 60], ⟨127, false, (127819/250000)⟩⟩]
def state42 : List Endpoint := [⟨127, false, (127819/250000)⟩, ⟨47, false, (344801/1000000)⟩, ⟨168, false, (2577/6250)⟩, ⟨568, true, (207619/1000000)⟩, ⟨678, true, (661/6250)⟩, ⟨356, false, (621327/1000000)⟩, ⟨36, true, (9039/62500)⟩, ⟨478, true, (97029/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [61, 10, 17, 86, 33, 48], ⟨278, true, (28113/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [51, 10, 26, 87, 88, 83, 45], ⟨378, true, (64831/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 75, 27, 86, 48, 41, 13], ⟨456, true, (7653/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [3, 76, 28, 87, 51, 31], ⟨168, true, (163317/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [62, 0, 20, 88, 65, 37], ⟨246, false, (119297/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 35, 83, 86, 101, 11], ⟨37, true, (31381/250000)⟩⟩, ⟨.polynomial 38, [15, 79], ⟨124, true, (147427/200000)⟩⟩, ⟨.polynomial 39, [80, 11], ⟨128, true, (70561/100000)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (70561/100000)⟩, ⟨124, true, (147427/200000)⟩, ⟨37, true, (31381/250000)⟩, ⟨246, false, (119297/200000)⟩, ⟨168, true, (163317/1000000)⟩, ⟨456, true, (7653/40000)⟩, ⟨378, true, (64831/500000)⟩, ⟨278, true, (28113/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [34, 97, 7], ⟨28, true, (175417/500000)⟩⟩, ⟨.polynomial 41, [3, 41, 33], ⟨34, true, (189551/500000)⟩⟩, ⟨.polynomial 42, [16, 103, 90], ⟨13, true, (5166/15625)⟩⟩, ⟨.polynomial 43, [5, 100, 9], ⟨38, true, (174093/500000)⟩⟩, ⟨.polynomial 44, [107, 106, 9], ⟨45, true, (15093/40000)⟩⟩, ⟨.polynomial 69, [107, 40, 16], ⟨58, true, (400693/1000000)⟩⟩, ⟨.polynomial 47, [107, 41, 10], ⟨18, true, (356391/1000000)⟩⟩, ⟨.polynomial 49, [101, 100, 26], ⟨245, true, (191621/500000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (191621/500000)⟩, ⟨18, true, (356391/1000000)⟩, ⟨58, true, (400693/1000000)⟩, ⟨45, true, (15093/40000)⟩, ⟨38, true, (174093/500000)⟩, ⟨13, true, (5166/15625)⟩, ⟨34, true, (189551/500000)⟩, ⟨28, true, (175417/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨245, true, (191621/500000)⟩, ⟨18, true, (356391/1000000)⟩, ⟨58, true, (400693/1000000)⟩, ⟨45, true, (15093/40000)⟩, ⟨38, true, (174093/500000)⟩, ⟨13, true, (5166/15625)⟩, ⟨34, true, (189551/500000)⟩, ⟨28, true, (175417/500000)⟩, ⟨128, true, (70561/100000)⟩, ⟨124, true, (147427/200000)⟩, ⟨246, false, (119297/200000)⟩, ⟨456, true, (7653/40000)⟩, ⟨378, true, (64831/500000)⟩, ⟨278, true, (28113/250000)⟩, ⟨127, false, (127819/250000)⟩, ⟨47, false, (344801/1000000)⟩, ⟨168, false, (2577/6250)⟩, ⟨568, true, (207619/1000000)⟩, ⟨678, true, (661/6250)⟩, ⟨356, false, (621327/1000000)⟩, ⟨478, true, (97029/1000000)⟩, ⟨468, true, (53411/500000)⟩, ⟨467, true, (27457/200000)⟩, ⟨147, true, (272219/1000000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨356, true, (319071/1000000)⟩, ⟨127, true, (295769/1000000)⟩, ⟨123, true, (166433/500000)⟩, ⟨57, true, (319071/1000000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨27, true, (72691/500000)⟩, ⟨68, true, (50037/500000)⟩, ⟨178, true, (19229/100000)⟩, ⟨358, true, (157031/1000000)⟩, ⟨248, true, (55697/500000)⟩, ⟨149, true, (131193/1000000)⟩, ⟨145, true, (33779/250000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 31, 33, 35, 37, 41, 42, 43, 44, 47, 49, 53, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [65, 64, 24], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 51, [30, 14, 19], ⟨268, true, (327981/1000000)⟩⟩, ⟨.polynomial 53, [62, 14, 34], ⟨138, true, (51869/125000)⟩⟩, ⟨.polynomial 54, [62, 15, 21], ⟨368, true, (164211/500000)⟩⟩, ⟨.polynomial 3, [10, 79, 81, 80, 51], ⟨36, true, (28927/200000)⟩⟩, ⟨.polynomial 4, [72, 13, 39, 31, 47], ⟨278, true, (112457/1000000)⟩⟩, ⟨.polynomial 5, [83, 65, 1, 68, 25], ⟨37, true, (62763/500000)⟩⟩, ⟨.polynomial 6, [16, 65, 41, 43, 50], ⟨148, true, (60583/500000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (60583/500000)⟩, ⟨37, true, (62763/500000)⟩, ⟨278, true, (112457/1000000)⟩, ⟨36, true, (28927/200000)⟩, ⟨368, true, (164211/500000)⟩, ⟨138, true, (51869/125000)⟩, ⟨268, true, (327981/1000000)⟩, ⟨129, true, (307973/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [8, 43, 17, 65, 49], ⟨145, true, (16947/125000)⟩⟩, ⟨.polynomial 57, [86, 67, 12, 42, 54], ⟨345, true, (141237/1000000)⟩⟩, ⟨.polynomial 10, [19, 65, 9, 1, 50], ⟨149, true, (131423/1000000)⟩⟩, ⟨.polynomial 58, [20, 65, 76, 34, 25], ⟨146, true, (183599/1000000)⟩⟩, ⟨.polynomial 11, [77, 8, 10, 73, 28], ⟨236, true, (148053/1000000)⟩⟩, ⟨.polynomial 13, [17, 71, 15, 76, 51], ⟨48, true, (131181/1000000)⟩⟩, ⟨.polynomial 14, [82, 6, 22, 77, 51], ⟨248, true, (22287/200000)⟩⟩, ⟨.polynomial 18, [24, 85, 7, 45, 0, 88, 54], ⟨47, true, (27941/200000)⟩⟩]
def state46 : List Endpoint := [⟨47, true, (27941/200000)⟩, ⟨248, true, (22287/200000)⟩, ⟨48, true, (131181/1000000)⟩, ⟨236, true, (148053/1000000)⟩, ⟨146, true, (183599/1000000)⟩, ⟨149, true, (131423/1000000)⟩, ⟨345, true, (141237/1000000)⟩, ⟨145, true, (16947/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 59, [6, 86, 74, 9, 79, 44, 31], ⟨358, true, (158011/1000000)⟩⟩, ⟨.polynomial 60, [42, 87, 76, 19, 79, 48, 65], ⟨567, true, (2667/20000)⟩⟩, ⟨.polynomial 61, [46, 3, 88, 18, 20, 85, 71], ⟨578, true, (15719/100000)⟩⟩, ⟨.polynomial 19, [92, 4, 89, 28, 20, 86, 72], ⟨178, true, (96223/500000)⟩⟩, ⟨.polynomial 71, [96, 28, 41, 99, 6, 85, 62], ⟨68, true, (100121/1000000)⟩⟩, ⟨.polynomial 62, [15, 26, 91, 48, 28, 81, 58], ⟨27, true, (36509/250000)⟩⟩, ⟨.polynomial 63, [40, 49, 16, 83, 20, 82, 59], ⟨267, true, (110383/1000000)⟩⟩, ⟨.polynomial 64, [50, 43, 20, 90, 91, 46, 62], ⟨347, true, (5731/50000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (5731/50000)⟩, ⟨267, true, (110383/1000000)⟩, ⟨27, true, (36509/250000)⟩, ⟨68, true, (100121/1000000)⟩, ⟨178, true, (96223/500000)⟩, ⟨578, true, (15719/100000)⟩, ⟨567, true, (2667/20000)⟩, ⟨358, true, (158011/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 26, [17, 8, 0], ⟨34, true, (379851/1000000)⟩⟩, ⟨.polynomial 28, [101, 99, 13], ⟨14, true, (369599/1000000)⟩⟩, ⟨.polynomial 30, [101, 97, 8], ⟨57, true, (6387/20000)⟩⟩, ⟨.polynomial 72, [102, 6, 44], ⟨58, true, (20037/50000)⟩⟩, ⟨.polynomial 31, [15, 93, 89], ⟨123, true, (334053/1000000)⟩⟩, ⟨.polynomial 33, [96, 6, 51], ⟨246, true, (85167/250000)⟩⟩, ⟨.polynomial 66, [95, 7, 84], ⟨127, true, (296383/1000000)⟩⟩, ⟨.polynomial 73, [8, 25, 49], ⟨268, true, (1643/5000)⟩⟩]
def state48 : List Endpoint := [⟨268, true, (1643/5000)⟩, ⟨127, true, (296383/1000000)⟩, ⟨246, true, (85167/250000)⟩, ⟨123, true, (334053/1000000)⟩, ⟨58, true, (20037/50000)⟩, ⟨57, true, (6387/20000)⟩, ⟨14, true, (369599/1000000)⟩, ⟨34, true, (379851/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨268, true, (1643/5000)⟩, ⟨127, true, (296383/1000000)⟩, ⟨246, true, (85167/250000)⟩, ⟨123, true, (334053/1000000)⟩, ⟨58, true, (20037/50000)⟩, ⟨57, true, (6387/20000)⟩, ⟨14, true, (369599/1000000)⟩, ⟨34, true, (379851/1000000)⟩, ⟨347, true, (5731/50000)⟩, ⟨267, true, (110383/1000000)⟩, ⟨27, true, (36509/250000)⟩, ⟨68, true, (100121/1000000)⟩, ⟨178, true, (96223/500000)⟩, ⟨578, true, (15719/100000)⟩, ⟨567, true, (2667/20000)⟩, ⟨358, true, (158011/1000000)⟩, ⟨47, true, (27941/200000)⟩, ⟨248, true, (22287/200000)⟩, ⟨48, true, (131181/1000000)⟩, ⟨146, true, (183599/1000000)⟩, ⟨149, true, (131423/1000000)⟩, ⟨345, true, (141237/1000000)⟩, ⟨145, true, (16947/125000)⟩, ⟨148, true, (60583/500000)⟩, ⟨37, true, (62763/500000)⟩, ⟨278, true, (112457/1000000)⟩, ⟨36, true, (28927/200000)⟩, ⟨368, true, (164211/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨245, true, (191621/500000)⟩, ⟨45, true, (15093/40000)⟩, ⟨128, true, (70561/100000)⟩, ⟨124, true, (147427/200000)⟩, ⟨246, false, (119297/200000)⟩, ⟨456, true, (7653/40000)⟩, ⟨468, true, (53411/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 35, 40, 41, 42, 43, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 34, [61, 58, 14], ⟨356, true, (6387/20000)⟩⟩, ⟨.polynomial 74, [3, 43], ⟨256, true, (110891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [53, 0, 76, 79, 73, 30, 56], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [52, 28, 72, 13, 53, 46], ⟨17, false, (274799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [53, 29, 73, 14, 34, 33, 61], ⟨457, true, (49459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [54, 30, 74, 15, 11, 37, 28], ⟨147, true, (272683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [55, 31, 75, 16, 81, 8, 41], ⟨467, true, (137539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 6, 81, 33, 25, 69, 64], ⟨468, true, (106911/1000000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (106911/1000000)⟩, ⟨467, true, (137539/1000000)⟩, ⟨147, true, (272683/1000000)⟩, ⟨457, true, (49459/250000)⟩, ⟨17, false, (274799/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨256, true, (110891/1000000)⟩, ⟨356, true, (6387/20000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 69, 13, 32, 26, 70, 65], ⟨478, true, (97051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [55, 43, 83, 84, 16, 85], ⟨36, true, (4523/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [56, 44, 84, 85, 58, 31], ⟨356, false, (310593/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [56, 30, 84, 86, 80, 2, 23], ⟨678, true, (52891/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [8, 65, 82, 85, 16, 67, 25], ⟨568, true, (104043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [54, 32, 77, 15, 51, 36], ⟨168, false, (205597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [55, 8, 15, 80, 66, 20], ⟨47, false, (344251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [56, 9, 16, 81, 56], ⟨127, false, (127703/250000)⟩⟩]
def state50 : List Endpoint := [⟨127, false, (127703/250000)⟩, ⟨47, false, (344251/1000000)⟩, ⟨168, false, (205597/500000)⟩, ⟨568, true, (104043/500000)⟩, ⟨678, true, (52891/500000)⟩, ⟨356, false, (310593/500000)⟩, ⟨36, true, (4523/31250)⟩, ⟨478, true, (97051/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [57, 10, 17, 82, 33, 47], ⟨278, true, (112549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [50, 10, 26, 83, 84, 79, 44], ⟨378, true, (25941/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 71, 27, 82, 47, 40, 13], ⟨456, true, (96001/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [3, 72, 28, 83, 50, 31], ⟨168, true, (81751/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [58, 0, 20, 84, 61, 37], ⟨246, false, (9317/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 35, 79, 82, 97, 11], ⟨37, true, (12557/100000)⟩⟩, ⟨.polynomial 38, [15, 75], ⟨124, true, (737389/1000000)⟩⟩, ⟨.polynomial 39, [76, 11], ⟨128, true, (22051/31250)⟩⟩]
def state51 : List Endpoint := [⟨128, true, (22051/31250)⟩, ⟨124, true, (737389/1000000)⟩, ⟨37, true, (12557/100000)⟩, ⟨246, false, (9317/15625)⟩, ⟨168, true, (81751/500000)⟩, ⟨456, true, (96001/500000)⟩, ⟨378, true, (25941/200000)⟩, ⟨278, true, (112549/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 40, [34, 93, 7], ⟨28, true, (70317/200000)⟩⟩, ⟨.polynomial 41, [3, 41, 33], ⟨34, true, (75979/200000)⟩⟩, ⟨.polynomial 42, [16, 99, 86], ⟨13, true, (20671/62500)⟩⟩, ⟨.polynomial 43, [5, 96, 9], ⟨38, true, (13931/40000)⟩⟩, ⟨.polynomial 44, [103, 102, 9], ⟨45, true, (189001/500000)⟩⟩, ⟨.polynomial 69, [103, 40, 16], ⟨58, true, (401207/1000000)⟩⟩, ⟨.polynomial 47, [103, 41, 10], ⟨18, true, (356623/1000000)⟩⟩, ⟨.polynomial 49, [97, 96, 26], ⟨245, true, (95959/250000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (95959/250000)⟩, ⟨18, true, (356623/1000000)⟩, ⟨58, true, (401207/1000000)⟩, ⟨45, true, (189001/500000)⟩, ⟨38, true, (13931/40000)⟩, ⟨13, true, (20671/62500)⟩, ⟨34, true, (75979/200000)⟩, ⟨28, true, (70317/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨245, true, (95959/250000)⟩, ⟨18, true, (356623/1000000)⟩, ⟨58, true, (401207/1000000)⟩, ⟨45, true, (189001/500000)⟩, ⟨38, true, (13931/40000)⟩, ⟨13, true, (20671/62500)⟩, ⟨34, true, (75979/200000)⟩, ⟨28, true, (70317/200000)⟩, ⟨128, true, (22051/31250)⟩, ⟨124, true, (737389/1000000)⟩, ⟨246, false, (9317/15625)⟩, ⟨456, true, (96001/500000)⟩, ⟨378, true, (25941/200000)⟩, ⟨278, true, (112549/1000000)⟩, ⟨127, false, (127703/250000)⟩, ⟨47, false, (344251/1000000)⟩, ⟨168, false, (205597/500000)⟩, ⟨568, true, (104043/500000)⟩, ⟨678, true, (52891/500000)⟩, ⟨356, false, (310593/500000)⟩, ⟨478, true, (97051/1000000)⟩, ⟨468, true, (106911/1000000)⟩, ⟨467, true, (137539/1000000)⟩, ⟨147, true, (272683/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨356, true, (6387/20000)⟩, ⟨127, true, (296383/1000000)⟩, ⟨123, true, (334053/1000000)⟩, ⟨57, true, (6387/20000)⟩, ⟨267, true, (110383/1000000)⟩, ⟨27, true, (36509/250000)⟩, ⟨68, true, (100121/1000000)⟩, ⟨178, true, (96223/500000)⟩, ⟨358, true, (158011/1000000)⟩, ⟨248, true, (22287/200000)⟩, ⟨149, true, (131423/1000000)⟩, ⟨145, true, (16947/125000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 31, 33, 35, 37, 41, 42, 43, 44, 47, 49, 52, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [64, 63, 24], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 51, [30, 14, 19], ⟨268, true, (164357/500000)⟩⟩, ⟨.polynomial 53, [61, 14, 34], ⟨138, true, (415151/1000000)⟩⟩, ⟨.polynomial 54, [61, 15, 21], ⟨368, true, (328487/1000000)⟩⟩, ⟨.polynomial 3, [10, 77, 79, 78, 51], ⟨36, true, (72371/500000)⟩⟩, ⟨.polynomial 4, [71, 13, 39, 31, 47], ⟨278, true, (14069/125000)⟩⟩, ⟨.polynomial 5, [81, 64, 1, 67, 25], ⟨37, true, (125571/1000000)⟩⟩, ⟨.polynomial 6, [16, 64, 41, 43, 50], ⟨148, true, (60641/500000)⟩⟩]
def state53 : List Endpoint := [⟨148, true, (60641/500000)⟩, ⟨37, true, (125571/1000000)⟩, ⟨278, true, (14069/125000)⟩, ⟨36, true, (72371/500000)⟩, ⟨368, true, (328487/1000000)⟩, ⟨138, true, (415151/1000000)⟩, ⟨268, true, (164357/500000)⟩, ⟨129, true, (153987/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [8, 43, 17, 64, 49], ⟨145, true, (135793/1000000)⟩⟩, ⟨.polynomial 57, [84, 66, 12, 42, 54], ⟨345, true, (141781/1000000)⟩⟩, ⟨.polynomial 10, [19, 64, 9, 1, 50], ⟨149, true, (131531/1000000)⟩⟩, ⟨.polynomial 58, [20, 64, 75, 34, 25], ⟨146, true, (22987/125000)⟩⟩, ⟨.polynomial 11, [76, 8, 10, 72, 28], ⟨236, true, (148639/1000000)⟩⟩, ⟨.polynomial 13, [17, 70, 15, 75, 51], ⟨48, true, (131287/1000000)⟩⟩, ⟨.polynomial 14, [81, 6, 22, 76, 51], ⟨248, true, (111453/1000000)⟩⟩, ⟨.polynomial 18, [24, 84, 7, 45, 0, 86, 54], ⟨47, true, (69927/500000)⟩⟩]
def state54 : List Endpoint := [⟨47, true, (69927/500000)⟩, ⟨248, true, (111453/1000000)⟩, ⟨48, true, (131287/1000000)⟩, ⟨236, true, (148639/1000000)⟩, ⟨146, true, (22987/125000)⟩, ⟨149, true, (131531/1000000)⟩, ⟨345, true, (141781/1000000)⟩, ⟨145, true, (135793/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 59, [6, 85, 73, 9, 78, 44, 31], ⟨358, true, (79249/500000)⟩⟩, ⟨.polynomial 60, [42, 86, 75, 19, 78, 48, 65], ⟨567, true, (66743/500000)⟩⟩, ⟨.polynomial 61, [46, 3, 87, 18, 20, 84, 70], ⟨578, true, (157393/1000000)⟩⟩, ⟨.polynomial 19, [90, 4, 88, 28, 20, 85, 71], ⟨178, true, (192519/1000000)⟩⟩, ⟨.polynomial 71, [94, 28, 41, 96, 6, 84, 62], ⟨68, true, (6259/62500)⟩⟩, ⟨.polynomial 62, [15, 26, 90, 48, 28, 80, 58], ⟨27, true, (146361/1000000)⟩⟩, ⟨.polynomial 63, [40, 49, 16, 82, 20, 81, 59], ⟨267, true, (110687/1000000)⟩⟩, ⟨.polynomial 64, [50, 43, 20, 89, 90, 46, 62], ⟨347, true, (2871/25000)⟩⟩]
def state55 : List Endpoint := [⟨347, true, (2871/25000)⟩, ⟨267, true, (110687/1000000)⟩, ⟨27, true, (146361/1000000)⟩, ⟨68, true, (6259/62500)⟩, ⟨178, true, (192519/1000000)⟩, ⟨578, true, (157393/1000000)⟩, ⟨567, true, (66743/500000)⟩, ⟨358, true, (79249/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 26, [17, 8, 0], ⟨34, true, (76053/200000)⟩⟩, ⟨.polynomial 28, [99, 97, 13], ⟨14, true, (46237/125000)⟩⟩, ⟨.polynomial 30, [99, 96, 8], ⟨57, true, (159743/500000)⟩⟩, ⟨.polynomial 72, [100, 6, 44], ⟨58, true, (40123/100000)⟩⟩, ⟨.polynomial 31, [15, 92, 88], ⟨123, true, (334639/1000000)⟩⟩, ⟨.polynomial 33, [95, 6, 51], ⟨246, true, (170613/500000)⟩⟩, ⟨.polynomial 66, [94, 7, 83], ⟨127, true, (296687/1000000)⟩⟩, ⟨.polynomial 73, [8, 25, 49], ⟨268, true, (329021/1000000)⟩⟩]
def state56 : List Endpoint := [⟨268, true, (329021/1000000)⟩, ⟨127, true, (296687/1000000)⟩, ⟨246, true, (170613/500000)⟩, ⟨123, true, (334639/1000000)⟩, ⟨58, true, (40123/100000)⟩, ⟨57, true, (159743/500000)⟩, ⟨14, true, (46237/125000)⟩, ⟨34, true, (76053/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨268, true, (329021/1000000)⟩, ⟨127, true, (296687/1000000)⟩, ⟨246, true, (170613/500000)⟩, ⟨123, true, (334639/1000000)⟩, ⟨58, true, (40123/100000)⟩, ⟨57, true, (159743/500000)⟩, ⟨14, true, (46237/125000)⟩, ⟨34, true, (76053/200000)⟩, ⟨347, true, (2871/25000)⟩, ⟨267, true, (110687/1000000)⟩, ⟨27, true, (146361/1000000)⟩, ⟨68, true, (6259/62500)⟩, ⟨178, true, (192519/1000000)⟩, ⟨578, true, (157393/1000000)⟩, ⟨567, true, (66743/500000)⟩, ⟨358, true, (79249/500000)⟩, ⟨47, true, (69927/500000)⟩, ⟨248, true, (111453/1000000)⟩, ⟨48, true, (131287/1000000)⟩, ⟨146, true, (22987/125000)⟩, ⟨149, true, (131531/1000000)⟩, ⟨345, true, (141781/1000000)⟩, ⟨145, true, (135793/1000000)⟩, ⟨148, true, (60641/500000)⟩, ⟨37, true, (125571/1000000)⟩, ⟨278, true, (14069/125000)⟩, ⟨36, true, (72371/500000)⟩, ⟨368, true, (328487/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨245, true, (95959/250000)⟩, ⟨45, true, (189001/500000)⟩, ⟨128, true, (22051/31250)⟩, ⟨124, true, (737389/1000000)⟩, ⟨246, false, (9317/15625)⟩, ⟨456, true, (96001/500000)⟩, ⟨468, true, (106911/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 35, 40, 41, 42, 43, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [60, 57, 14], ⟨356, true, (159743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [50, 26, 69, 11, 51, 44], ⟨17, false, (549471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [51, 27, 70, 12, 32, 31, 58], ⟨457, true, (99059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [52, 28, 71, 13, 9, 35, 26], ⟨147, true, (2729/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [53, 29, 72, 14, 77, 6, 39], ⟨467, true, (68831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 4, 77, 31, 23, 66, 61], ⟨468, true, (21391/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [54, 66, 11, 30, 24, 67, 62], ⟨478, true, (48531/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [53, 41, 79, 80, 14, 81], ⟨36, true, (18099/125000)⟩⟩]
def state57 : List Endpoint := [⟨36, true, (18099/125000)⟩, ⟨478, true, (48531/500000)⟩, ⟨468, true, (21391/200000)⟩, ⟨467, true, (68831/500000)⟩, ⟨147, true, (2729/10000)⟩, ⟨457, true, (99059/500000)⟩, ⟨17, false, (549471/1000000)⟩, ⟨356, true, (159743/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [54, 42, 80, 81, 56, 29], ⟨356, false, (621113/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [54, 28, 80, 82, 77, 2, 21], ⟨678, true, (105793/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [8, 62, 79, 81, 14, 64, 23], ⟨568, true, (41663/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [52, 30, 74, 13, 49, 34], ⟨168, false, (410647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [53, 8, 13, 77, 63, 18], ⟨47, false, (343981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 9, 14, 78, 54], ⟨127, false, (102119/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [55, 10, 15, 79, 31, 45], ⟨278, true, (28149/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [48, 10, 24, 80, 81, 76, 42], ⟨378, true, (129727/1000000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (129727/1000000)⟩, ⟨278, true, (28149/250000)⟩, ⟨127, false, (102119/200000)⟩, ⟨47, false, (343981/1000000)⟩, ⟨168, false, (410647/1000000)⟩, ⟨568, true, (41663/200000)⟩, ⟨678, true, (105793/1000000)⟩, ⟨356, false, (621113/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 68, 25, 79, 45, 38, 13], ⟨456, true, (192323/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [3, 69, 26, 80, 48, 29], ⟨168, true, (163589/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [56, 0, 18, 81, 59, 35], ⟨246, false, (119239/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 33, 76, 79, 93, 11], ⟨37, true, (125593/1000000)⟩⟩, ⟨.polynomial 38, [15, 72], ⟨124, true, (92189/125000)⟩⟩, ⟨.polynomial 39, [73, 11], ⟨128, true, (705643/1000000)⟩⟩, ⟨.polynomial 40, [32, 90, 7], ⟨28, true, (351957/1000000)⟩⟩, ⟨.polynomial 41, [3, 39, 31], ⟨34, true, (380287/1000000)⟩⟩]
def state59 : List Endpoint := [⟨34, true, (380287/1000000)⟩, ⟨28, true, (351957/1000000)⟩, ⟨128, true, (705643/1000000)⟩, ⟨124, true, (92189/125000)⟩, ⟨37, true, (125593/1000000)⟩, ⟨246, false, (119239/200000)⟩, ⟨168, true, (163589/1000000)⟩, ⟨456, true, (192323/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 42, [16, 95, 83], ⟨13, true, (41349/125000)⟩⟩, ⟨.polynomial 43, [5, 93, 9], ⟨38, true, (2177/6250)⟩⟩, ⟨.polynomial 44, [99, 98, 9], ⟨45, true, (378323/1000000)⟩⟩, ⟨.polynomial 69, [99, 38, 16], ⟨58, true, (401459/1000000)⟩⟩, ⟨.polynomial 47, [99, 39, 10], ⟨18, true, (356733/1000000)⟩⟩, ⟨.polynomial 49, [94, 93, 26], ⟨245, true, (192059/500000)⟩⟩, ⟨.polynomial 51, [39, 15, 20], ⟨268, true, (82269/250000)⟩⟩, ⟨.polynomial 53, [89, 15, 43], ⟨138, true, (207623/500000)⟩⟩]
def state60 : List Endpoint := [⟨138, true, (207623/500000)⟩, ⟨268, true, (82269/250000)⟩, ⟨245, true, (192059/500000)⟩, ⟨18, true, (356733/1000000)⟩, ⟨58, true, (401459/1000000)⟩, ⟨45, true, (378323/1000000)⟩, ⟨38, true, (2177/6250)⟩, ⟨13, true, (41349/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨138, true, (207623/500000)⟩, ⟨268, true, (82269/250000)⟩, ⟨245, true, (192059/500000)⟩, ⟨18, true, (356733/1000000)⟩, ⟨58, true, (401459/1000000)⟩, ⟨45, true, (378323/1000000)⟩, ⟨38, true, (2177/6250)⟩, ⟨13, true, (41349/125000)⟩, ⟨34, true, (380287/1000000)⟩, ⟨28, true, (351957/1000000)⟩, ⟨128, true, (705643/1000000)⟩, ⟨124, true, (92189/125000)⟩, ⟨37, true, (125593/1000000)⟩, ⟨246, false, (119239/200000)⟩, ⟨456, true, (192323/1000000)⟩, ⟨378, true, (129727/1000000)⟩, ⟨127, false, (102119/200000)⟩, ⟨47, false, (343981/1000000)⟩, ⟨168, false, (410647/1000000)⟩, ⟨568, true, (41663/200000)⟩, ⟨678, true, (105793/1000000)⟩, ⟨478, true, (48531/500000)⟩, ⟨468, true, (21391/200000)⟩, ⟨467, true, (68831/500000)⟩, ⟨147, true, (2729/10000)⟩, ⟨356, true, (159743/500000)⟩, ⟨127, true, (296687/1000000)⟩, ⟨123, true, (334639/1000000)⟩, ⟨57, true, (159743/500000)⟩, ⟨27, true, (146361/1000000)⟩, ⟨68, true, (6259/62500)⟩, ⟨358, true, (79249/500000)⟩, ⟨248, true, (111453/1000000)⟩, ⟨149, true, (131531/1000000)⟩, ⟨145, true, (135793/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 31, 33, 35, 37, 42, 43, 47, 49, 52, 54, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [57, 15, 20], ⟨368, true, (8213/25000)⟩⟩, ⟨.polynomial 3, [9, 73, 75, 74, 47], ⟨36, true, (28959/200000)⟩⟩, ⟨.polynomial 4, [67, 12, 34, 28, 43], ⟨278, true, (112597/1000000)⟩⟩, ⟨.polynomial 6, [14, 59, 35, 37, 45], ⟨148, true, (121337/1000000)⟩⟩, ⟨.polynomial 56, [6, 37, 15, 59, 44], ⟨145, true, (16987/125000)⟩⟩, ⟨.polynomial 57, [79, 61, 10, 36, 49], ⟨345, true, (142049/1000000)⟩⟩, ⟨.polynomial 10, [17, 59, 41, 1, 45], ⟨149, true, (65791/500000)⟩⟩, ⟨.polynomial 58, [18, 59, 70, 31, 23], ⟨146, true, (46009/250000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (46009/250000)⟩, ⟨149, true, (65791/500000)⟩, ⟨345, true, (142049/1000000)⟩, ⟨145, true, (16987/125000)⟩, ⟨148, true, (121337/1000000)⟩, ⟨278, true, (112597/1000000)⟩, ⟨36, true, (28959/200000)⟩, ⟨368, true, (8213/25000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 11, [71, 7, 9, 67, 26], ⟨236, true, (148927/1000000)⟩⟩, ⟨.polynomial 13, [15, 65, 13, 70, 46], ⟨48, true, (131339/1000000)⟩⟩, ⟨.polynomial 14, [76, 6, 20, 71, 46], ⟨248, true, (55731/500000)⟩⟩, ⟨.polynomial 18, [22, 79, 7, 40, 0, 81, 49], ⟨47, true, (139927/1000000)⟩⟩, ⟨.polynomial 59, [6, 80, 68, 24, 73, 40, 29], ⟨358, true, (79369/500000)⟩⟩, ⟨.polynomial 60, [38, 81, 70, 17, 73, 43, 60], ⟨567, true, (133553/1000000)⟩⟩, ⟨.polynomial 61, [42, 3, 82, 16, 18, 79, 65], ⟨578, true, (157491/1000000)⟩⟩, ⟨.polynomial 19, [85, 4, 83, 26, 18, 80, 66], ⟨178, true, (96277/500000)⟩⟩]
def state62 : List Endpoint := [⟨178, true, (96277/500000)⟩, ⟨578, true, (157491/1000000)⟩, ⟨567, true, (133553/1000000)⟩, ⟨358, true, (79369/500000)⟩, ⟨47, true, (139927/1000000)⟩, ⟨248, true, (55731/500000)⟩, ⟨48, true, (131339/1000000)⟩, ⟨236, true, (148927/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 71, [89, 26, 38, 91, 6, 79, 57], ⟨68, true, (25039/250000)⟩⟩, ⟨.polynomial 62, [14, 24, 85, 44, 26, 75, 53], ⟨27, true, (146521/1000000)⟩⟩, ⟨.polynomial 63, [38, 45, 15, 77, 19, 76, 54], ⟨267, true, (110837/1000000)⟩⟩, ⟨.polynomial 64, [46, 40, 19, 84, 85, 43, 57], ⟨347, true, (57473/500000)⟩⟩, ⟨.polynomial 26, [32, 8, 0], ⟨34, true, (190233/500000)⟩⟩, ⟨.polynomial 28, [94, 92, 13], ⟨14, true, (92509/250000)⟩⟩, ⟨.polynomial 30, [94, 91, 8], ⟨57, true, (319553/1000000)⟩⟩, ⟨.polynomial 72, [95, 6, 42], ⟨58, true, (401471/1000000)⟩⟩]
def state63 : List Endpoint := [⟨58, true, (401471/1000000)⟩, ⟨57, true, (319553/1000000)⟩, ⟨14, true, (92509/250000)⟩, ⟨34, true, (190233/500000)⟩, ⟨347, true, (57473/500000)⟩, ⟨267, true, (110837/1000000)⟩, ⟨27, true, (146521/1000000)⟩, ⟨68, true, (25039/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 31, [15, 87, 83], ⟨123, true, (334927/1000000)⟩⟩, ⟨.polynomial 33, [90, 6, 48], ⟨246, true, (341499/1000000)⟩⟩, ⟨.polynomial 66, [89, 7, 78], ⟨127, true, (296837/1000000)⟩⟩, ⟨.polynomial 73, [8, 24, 47], ⟨268, true, (329227/1000000)⟩⟩, ⟨.polynomial 34, [88, 85, 14], ⟨356, true, (319553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [78, 26, 97, 11, 79, 72], ⟨17, false, (549411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [79, 27, 98, 12, 35, 32, 86], ⟨457, true, (198251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [80, 28, 99, 13, 9, 42, 27], ⟨147, true, (273003/1000000)⟩⟩]
def state64 : List Endpoint := [⟨147, true, (273003/1000000)⟩, ⟨457, true, (198251/1000000)⟩, ⟨17, false, (549411/1000000)⟩, ⟨356, true, (319553/1000000)⟩, ⟨268, true, (329227/1000000)⟩, ⟨127, true, (296837/1000000)⟩, ⟨246, true, (341499/1000000)⟩, ⟨123, true, (334927/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨147, true, (273003/1000000)⟩, ⟨457, true, (198251/1000000)⟩, ⟨17, false, (549411/1000000)⟩, ⟨356, true, (319553/1000000)⟩, ⟨268, true, (329227/1000000)⟩, ⟨127, true, (296837/1000000)⟩, ⟨246, true, (341499/1000000)⟩, ⟨123, true, (334927/1000000)⟩, ⟨58, true, (401471/1000000)⟩, ⟨57, true, (319553/1000000)⟩, ⟨34, true, (190233/500000)⟩, ⟨347, true, (57473/500000)⟩, ⟨267, true, (110837/1000000)⟩, ⟨27, true, (146521/1000000)⟩, ⟨68, true, (25039/250000)⟩, ⟨178, true, (96277/500000)⟩, ⟨578, true, (157491/1000000)⟩, ⟨567, true, (133553/1000000)⟩, ⟨358, true, (79369/500000)⟩, ⟨47, true, (139927/1000000)⟩, ⟨248, true, (55731/500000)⟩, ⟨48, true, (131339/1000000)⟩, ⟨146, true, (46009/250000)⟩, ⟨149, true, (65791/500000)⟩, ⟨345, true, (142049/1000000)⟩, ⟨145, true, (16987/125000)⟩, ⟨148, true, (121337/1000000)⟩, ⟨278, true, (112597/1000000)⟩, ⟨36, true, (28959/200000)⟩, ⟨368, true, (8213/25000)⟩, ⟨245, true, (192059/500000)⟩, ⟨128, true, (705643/1000000)⟩, ⟨37, true, (125593/1000000)⟩, ⟨246, false, (119239/200000)⟩, ⟨456, true, (192323/1000000)⟩, ⟨468, true, (21391/200000)⟩, ⟨129, true, (153987/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 42, 44, 45, 46, 54, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [49, 27, 68, 13, 73, 6, 35], ⟨467, true, (68861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 4, 73, 29, 22, 62, 57], ⟨468, true, (106977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 62, 11, 34, 23, 63, 58], ⟨478, true, (97067/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [49, 37, 75, 76, 13, 77], ⟨36, true, (144819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [50, 38, 76, 77, 52, 28], ⟨356, false, (155269/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [50, 27, 76, 78, 73, 2, 20], ⟨678, true, (52899/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [8, 58, 75, 77, 14, 60, 22], ⟨568, true, (104213/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [48, 29, 70, 13, 46, 33], ⟨168, false, (20519/50000)⟩⟩]
def state65 : List Endpoint := [⟨168, false, (20519/50000)⟩, ⟨568, true, (104213/500000)⟩, ⟨678, true, (52899/500000)⟩, ⟨356, false, (155269/250000)⟩, ⟨36, true, (144819/1000000)⟩, ⟨478, true, (97067/1000000)⟩, ⟨468, true, (106977/1000000)⟩, ⟨467, true, (68861/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [49, 8, 13, 73, 49], ⟨127, false, (127623/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [50, 9, 14, 74, 29, 40], ⟨278, true, (5631/50000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [43, 9, 22, 75, 76, 71, 39], ⟨378, true, (64869/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 63, 23, 74, 41, 36, 12], ⟨456, true, (48119/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [3, 64, 24, 75, 43, 27], ⟨168, true, (163631/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [52, 0, 17, 76, 54, 33], ⟨246, false, (11923/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [9, 31, 71, 74, 88, 10], ⟨37, true, (31401/250000)⟩⟩, ⟨.polynomial 38, [14, 67], ⟨124, true, (184393/250000)⟩⟩]
def state66 : List Endpoint := [⟨124, true, (184393/250000)⟩, ⟨37, true, (31401/250000)⟩, ⟨246, false, (11923/20000)⟩, ⟨168, true, (163631/1000000)⟩, ⟨456, true, (48119/250000)⟩, ⟨378, true, (64869/500000)⟩, ⟨278, true, (5631/50000)⟩, ⟨127, false, (127623/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 39, [68, 10], ⟨128, true, (44103/62500)⟩⟩, ⟨.polynomial 40, [30, 85, 7], ⟨28, true, (352141/1000000)⟩⟩, ⟨.polynomial 41, [3, 37, 29], ⟨34, true, (380477/1000000)⟩⟩, ⟨.polynomial 42, [15, 90, 78], ⟨13, true, (330819/1000000)⟩⟩, ⟨.polynomial 43, [5, 88, 9], ⟨38, true, (174171/500000)⟩⟩, ⟨.polynomial 44, [94, 93, 9], ⟨45, true, (94619/250000)⟩⟩, ⟨.polynomial 69, [94, 36, 15], ⟨58, true, (200791/500000)⟩⟩, ⟨.polynomial 47, [94, 37, 10], ⟨18, true, (356787/1000000)⟩⟩]
def state67 : List Endpoint := [⟨18, true, (356787/1000000)⟩, ⟨58, true, (200791/500000)⟩, ⟨45, true, (94619/250000)⟩, ⟨38, true, (174171/500000)⟩, ⟨13, true, (330819/1000000)⟩, ⟨34, true, (380477/1000000)⟩, ⟨28, true, (352141/1000000)⟩, ⟨128, true, (44103/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 49, [89, 88, 25], ⟨245, true, (384251/1000000)⟩⟩, ⟨.polynomial 51, [37, 15, 19], ⟨268, true, (65851/200000)⟩⟩, ⟨.polynomial 53, [84, 15, 41], ⟨138, true, (103823/250000)⟩⟩, ⟨.polynomial 54, [84, 16, 21], ⟨368, true, (41067/125000)⟩⟩, ⟨.polynomial 3, [9, 100, 102, 101, 74], ⟨36, true, (7241/50000)⟩⟩, ⟨.polynomial 5, [103, 86, 0, 89, 24], ⟨37, true, (25121/200000)⟩⟩, ⟨.polynomial 6, [14, 86, 50, 55, 72], ⟨148, true, (30341/250000)⟩⟩, ⟨.polynomial 56, [6, 54, 15, 86, 71], ⟨145, true, (16993/125000)⟩⟩]
def state68 : List Endpoint := [⟨145, true, (16993/125000)⟩, ⟨148, true, (30341/250000)⟩, ⟨37, true, (25121/200000)⟩, ⟨36, true, (7241/50000)⟩, ⟨368, true, (41067/125000)⟩, ⟨138, true, (103823/250000)⟩, ⟨268, true, (65851/200000)⟩, ⟨245, true, (384251/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨145, true, (16993/125000)⟩, ⟨148, true, (30341/250000)⟩, ⟨37, true, (25121/200000)⟩, ⟨368, true, (41067/125000)⟩, ⟨138, true, (103823/250000)⟩, ⟨268, true, (65851/200000)⟩, ⟨245, true, (384251/1000000)⟩, ⟨18, true, (356787/1000000)⟩, ⟨58, true, (200791/500000)⟩, ⟨45, true, (94619/250000)⟩, ⟨38, true, (174171/500000)⟩, ⟨13, true, (330819/1000000)⟩, ⟨28, true, (352141/1000000)⟩, ⟨128, true, (44103/62500)⟩, ⟨124, true, (184393/250000)⟩, ⟨246, false, (11923/20000)⟩, ⟨456, true, (48119/250000)⟩, ⟨278, true, (5631/50000)⟩, ⟨127, false, (127623/250000)⟩, ⟨168, false, (20519/50000)⟩, ⟨568, true, (104213/500000)⟩, ⟨678, true, (52899/500000)⟩, ⟨478, true, (97067/1000000)⟩, ⟨468, true, (106977/1000000)⟩, ⟨467, true, (68861/500000)⟩, ⟨147, true, (273003/1000000)⟩, ⟨356, true, (319553/1000000)⟩, ⟨123, true, (334927/1000000)⟩, ⟨57, true, (319553/1000000)⟩, ⟨27, true, (146521/1000000)⟩, ⟨68, true, (25039/250000)⟩, ⟨358, true, (79369/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 35, 39, 41, 45, 46, 50, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 57, [67, 50, 9, 31, 39], ⟨345, true, (7109/50000)⟩⟩, ⟨.polynomial 58, [15, 48, 58, 26, 19], ⟨146, true, (184103/1000000)⟩⟩, ⟨.polynomial 11, [59, 5, 7, 55, 21], ⟨236, true, (37267/250000)⟩⟩, ⟨.polynomial 13, [13, 53, 11, 58, 37], ⟨48, true, (32841/250000)⟩⟩, ⟨.polynomial 14, [63, 5, 17, 59, 37], ⟨248, true, (55733/500000)⟩⟩, ⟨.polynomial 18, [19, 66, 6, 34, 0, 68, 40], ⟨47, true, (139963/1000000)⟩⟩, ⟨.polynomial 60, [32, 67, 57, 14, 60, 36, 48], ⟨567, true, (66793/500000)⟩⟩, ⟨.polynomial 61, [35, 2, 68, 13, 15, 65, 53], ⟨578, true, (78769/500000)⟩⟩]
def state69 : List Endpoint := [⟨578, true, (78769/500000)⟩, ⟨567, true, (66793/500000)⟩, ⟨47, true, (139963/1000000)⟩, ⟨248, true, (55733/500000)⟩, ⟨48, true, (32841/250000)⟩, ⟨236, true, (37267/250000)⟩, ⟨146, true, (184103/1000000)⟩, ⟨345, true, (7109/50000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 19, [71, 3, 69, 22, 15, 66, 54], ⟨178, true, (192571/1000000)⟩⟩, ⟨.polynomial 71, [75, 22, 32, 77, 5, 66, 45], ⟨68, true, (100161/1000000)⟩⟩, ⟨.polynomial 62, [27, 21, 71, 37, 22, 62, 43], ⟨27, true, (733/5000)⟩⟩, ⟨.polynomial 63, [32, 38, 28, 64, 16, 63, 44], ⟨267, true, (110911/1000000)⟩⟩, ⟨.polynomial 64, [39, 34, 16, 70, 71, 37, 47], ⟨347, true, (57499/500000)⟩⟩, ⟨.polynomial 26, [15, 7, 0], ⟨34, true, (190283/500000)⟩⟩, ⟨.polynomial 28, [80, 78, 12], ⟨14, true, (370103/1000000)⟩⟩, ⟨.polynomial 30, [80, 77, 8], ⟨57, true, (159793/500000)⟩⟩]
def state70 : List Endpoint := [⟨57, true, (159793/500000)⟩, ⟨14, true, (370103/1000000)⟩, ⟨34, true, (190283/500000)⟩, ⟨347, true, (57499/500000)⟩, ⟨267, true, (110911/1000000)⟩, ⟨27, true, (733/5000)⟩, ⟨68, true, (100161/1000000)⟩, ⟨178, true, (192571/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [81, 6, 36], ⟨58, true, (401587/1000000)⟩⟩, ⟨.polynomial 31, [14, 74, 70], ⟨123, true, (83767/250000)⟩⟩, ⟨.polynomial 33, [76, 6, 42], ⟨246, true, (341633/1000000)⟩⟩, ⟨.polynomial 66, [76, 7, 66], ⟨127, true, (296911/1000000)⟩⟩, ⟨.polynomial 34, [74, 71, 13], ⟨356, true, (159793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [65, 38, 82, 10, 66, 59], ⟨17, false, (27469/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [66, 39, 83, 11, 7, 36, 23], ⟨147, true, (136527/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [67, 40, 84, 12, 89, 4, 46], ⟨467, true, (17219/125000)⟩⟩]
def state71 : List Endpoint := [⟨467, true, (17219/125000)⟩, ⟨147, true, (136527/500000)⟩, ⟨17, false, (27469/50000)⟩, ⟨356, true, (159793/500000)⟩, ⟨127, true, (296911/1000000)⟩, ⟨246, true, (341633/1000000)⟩, ⟨123, true, (83767/250000)⟩, ⟨58, true, (401587/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [67, 78, 8, 26, 20, 79, 74], ⟨478, true, (9707/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [66, 41, 90, 91, 11, 92], ⟨36, true, (2263/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [67, 42, 91, 92, 69, 25], ⟨356, false, (621059/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [67, 25, 91, 93, 88, 2, 18], ⟨678, true, (529/5000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [6, 75, 90, 92, 11, 77, 20], ⟨568, true, (1303/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [65, 27, 86, 10, 64, 30], ⟨168, false, (410249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 7, 10, 88, 66], ⟨127, false, (510441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [67, 8, 11, 89, 26, 44], ⟨278, true, (112631/1000000)⟩⟩]
def state72 : List Endpoint := [⟨278, true, (112631/1000000)⟩, ⟨127, false, (510441/1000000)⟩, ⟨168, false, (410249/1000000)⟩, ⟨568, true, (1303/6250)⟩, ⟨678, true, (529/5000)⟩, ⟨356, false, (621059/1000000)⟩, ⟨36, true, (2263/15625)⟩, ⟨478, true, (9707/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨278, true, (112631/1000000)⟩, ⟨127, false, (510441/1000000)⟩, ⟨168, false, (410249/1000000)⟩, ⟨568, true, (1303/6250)⟩, ⟨678, true, (529/5000)⟩, ⟨356, false, (621059/1000000)⟩, ⟨36, true, (2263/15625)⟩, ⟨467, true, (17219/125000)⟩, ⟨147, true, (136527/500000)⟩, ⟨356, true, (159793/500000)⟩, ⟨123, true, (83767/250000)⟩, ⟨347, true, (57499/500000)⟩, ⟨267, true, (110911/1000000)⟩, ⟨27, true, (733/5000)⟩, ⟨68, true, (100161/1000000)⟩, ⟨178, true, (192571/1000000)⟩, ⟨567, true, (66793/500000)⟩, ⟨47, true, (139963/1000000)⟩, ⟨248, true, (55733/500000)⟩, ⟨145, true, (16993/125000)⟩, ⟨368, true, (41067/125000)⟩, ⟨128, true, (44103/62500)⟩, ⟨246, false, (11923/20000)⟩, ⟨129, true, (153987/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 14, 19, 20, 21, 22, 23, 25, 26, 27, 32, 35, 45, 47, 64, 65, 66, 68, 69, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [22, 7, 12, 44, 45, 41, 20], ⟨378, true, (129743/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [2, 35, 13, 44, 22, 16], ⟨168, true, (163651/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [7, 18, 39, 42, 55, 8], ⟨37, true, (12561/100000)⟩⟩, ⟨.polynomial 38, [10, 37], ⟨124, true, (368801/500000)⟩⟩, ⟨.polynomial 39, [38, 8], ⟨128, true, (14113/20000)⟩⟩, ⟨.polynomial 40, [18, 52, 5], ⟨28, true, (352231/1000000)⟩⟩, ⟨.polynomial 41, [3, 23, 17], ⟨34, true, (380571/1000000)⟩⟩, ⟨.polynomial 42, [13, 57, 46], ⟨13, true, (20677/62500)⟩⟩]
def state73 : List Endpoint := [⟨13, true, (20677/62500)⟩, ⟨34, true, (380571/1000000)⟩, ⟨28, true, (352231/1000000)⟩, ⟨128, true, (14113/20000)⟩, ⟨124, true, (368801/500000)⟩, ⟨37, true, (12561/100000)⟩, ⟨168, true, (163651/1000000)⟩, ⟨378, true, (129743/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 43, [5, 55, 7], ⟨38, true, (348353/1000000)⟩⟩, ⟨.polynomial 69, [60, 23, 12], ⟨58, true, (401641/1000000)⟩⟩, ⟨.polynomial 47, [60, 24, 8], ⟨18, true, (89203/250000)⟩⟩, ⟨.polynomial 51, [23, 11, 15], ⟨268, true, (164671/500000)⟩⟩, ⟨.polynomial 54, [49, 11, 16], ⟨368, true, (328543/1000000)⟩⟩, ⟨.polynomial 3, [6, 64, 66, 65, 42], ⟨36, true, (144833/1000000)⟩⟩, ⟨.polynomial 6, [10, 50, 32, 33, 41], ⟨148, true, (3793/31250)⟩⟩, ⟨.polynomial 58, [11, 49, 58, 23, 16], ⟨146, true, (23017/125000)⟩⟩]
def state74 : List Endpoint := [⟨146, true, (23017/125000)⟩, ⟨148, true, (3793/31250)⟩, ⟨36, true, (144833/1000000)⟩, ⟨368, true, (328543/1000000)⟩, ⟨268, true, (164671/500000)⟩, ⟨18, true, (89203/250000)⟩, ⟨58, true, (401641/1000000)⟩, ⟨38, true, (348353/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 11, [59, 3, 4, 55, 18], ⟨236, true, (9321/62500)⟩⟩, ⟨.polynomial 13, [8, 53, 7, 58, 42], ⟨48, true, (8211/62500)⟩⟩, ⟨.polynomial 14, [63, 3, 13, 59, 42], ⟨248, true, (27867/250000)⟩⟩, ⟨.polynomial 60, [28, 66, 56, 9, 59, 33, 49], ⟨567, true, (66801/500000)⟩⟩, ⟨.polynomial 19, [69, 1, 67, 16, 9, 64, 53], ⟨178, true, (192579/1000000)⟩⟩, ⟨.polynomial 62, [21, 13, 68, 31, 15, 59, 45], ⟨27, true, (73319/500000)⟩⟩, ⟨.polynomial 63, [26, 32, 22, 61, 10, 60, 46], ⟨267, true, (110947/1000000)⟩⟩, ⟨.polynomial 25, [1, 70, 23], ⟨28, true, (352269/1000000)⟩⟩]
def state75 : List Endpoint := [⟨28, true, (352269/1000000)⟩, ⟨267, true, (110947/1000000)⟩, ⟨27, true, (73319/500000)⟩, ⟨178, true, (192579/1000000)⟩, ⟨567, true, (66801/500000)⟩, ⟨248, true, (27867/250000)⟩, ⟨48, true, (8211/62500)⟩, ⟨236, true, (9321/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨28, true, (352269/1000000)⟩, ⟨267, true, (110947/1000000)⟩, ⟨27, true, (73319/500000)⟩, ⟨178, true, (192579/1000000)⟩, ⟨567, true, (66801/500000)⟩, ⟨248, true, (27867/250000)⟩, ⟨48, true, (8211/62500)⟩, ⟨236, true, (9321/62500)⟩, ⟨146, true, (23017/125000)⟩, ⟨148, true, (3793/31250)⟩, ⟨36, true, (144833/1000000)⟩, ⟨368, true, (328543/1000000)⟩, ⟨38, true, (348353/1000000)⟩, ⟨128, true, (14113/20000)⟩, ⟨124, true, (368801/500000)⟩, ⟨37, true, (12561/100000)⟩, ⟨278, true, (112631/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 19, 20, 21, 24, 47, 50, 52, 55, 56, 58, 59, 60, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 75, [10, 35, 25], ⟨13, true, (330833/1000000)⟩⟩, ⟨.polynomial 28, [38, 36, 9], ⟨14, true, (46267/125000)⟩⟩, ⟨.polynomial 30, [38, 35, 6], ⟨57, true, (159801/500000)⟩⟩, ⟨.polynomial 31, [10, 32, 28], ⟨123, true, (10473/31250)⟩⟩, ⟨.polynomial 66, [33, 5, 26], ⟨127, true, (296947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [26, 21, 37, 7, 3, 19, 14], ⟨147, true, (136539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [26, 32, 3, 21, 12, 33, 30], ⟨478, true, (97071/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [26, 15, 42, 44, 39, 0, 10], ⟨678, true, (105801/1000000)⟩⟩]
def state76 : List Endpoint := [⟨678, true, (105801/1000000)⟩, ⟨478, true, (97071/1000000)⟩, ⟨147, true, (136539/500000)⟩, ⟨127, true, (296947/1000000)⟩, ⟨123, true, (10473/31250)⟩, ⟨57, true, (159801/500000)⟩, ⟨14, true, (46267/125000)⟩, ⟨13, true, (330833/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [26, 2, 3, 38, 13, 21], ⟨278, true, (28159/250000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (28159/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-348353/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-330833/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-10473/31250),[])]
def factor3 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-14113/20000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-328543/1000000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-97071/1000000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-105801/1000000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-296947/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,8,6) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-352269/1000000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-28159/250000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (348353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((348353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (330833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((330833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (10473/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((10473/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (14113/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((14113/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨368, true, (328543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((328543/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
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
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (97071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((97071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (105801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((105801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨127, true, (296947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((296947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,8,6) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (352269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((352269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (28159/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((28159/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((154417/1000000),(56923/125000)), ((33847/250000),(90361/200000)), ((14823/25000),(419883/500000)), ((245819/500000),(419883/500000)), ((14823/25000),(419883/500000)), ((725877/1000000),(841327/1000000)), ((30321/200000),(392201/1000000)), ((161283/500000),(58433/100000)), ((103539/250000),(750881/1000000)), ((165937/1000000),(28377/62500)), ((438817/500000),1), ((131591/500000),(31657/55000)), ((253657/1000000),(500503/1000000)), ((917493/1000000),1)]

def box0 : Box := [((31/251),(124761/250000)), ((31/251),(98827/200000)), ((529671/1000000),(86761/100000)), ((23343/55000),(220/251)), ((286963/500000),(220/251)), ((723977/1000000),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((847483/1000000),1), ((6961/40000),(31657/55000)), ((118499/500000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(6961/40000)⟩, ⟨1,0,false,(124761/250000)⟩, ⟨2,1,false,(98827/200000)⟩, ⟨3,5,true,(723977/1000000)⟩, ⟨3,10,true,(847483/1000000)⟩, ⟨4,12,true,(118499/500000)⟩, ⟨5,2,false,(86761/100000)⟩, ⟨6,4,true,(286963/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(124761/250000)), ((31/251),(98827/200000)), ((529671/1000000),(86761/100000)), ((23343/55000),(220/251)), ((286963/500000),(220/251)), ((723977/1000000),(854573/1000000)), ((127211/1000000),(487463/1000000)), ((25367/100000),(622083/1000000)), ((370523/1000000),(172363/200000)), ((62491/500000),(111089/200000)), ((847483/1000000),1), ((6961/40000),(31657/55000)), ((118499/500000),(269783/500000)), ((226179/250000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(854573/1000000)⟩, ⟨6,12,false,(269783/500000)⟩, ⟨6,13,true,(226179/250000)⟩, ⟨7,6,false,(487463/1000000)⟩, ⟨8,6,true,(127211/1000000)⟩, ⟨9,7,false,(622083/1000000)⟩, ⟨10,9,true,(62491/500000)⟩, ⟨11,8,false,(172363/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(124761/250000)), ((31/251),(98827/200000)), ((529671/1000000),(86761/100000)), ((23343/55000),(220/251)), ((286963/500000),(220/251)), ((723977/1000000),(854573/1000000)), ((71213/500000),(429397/1000000)), ((50957/200000),(622083/1000000)), ((80511/200000),(778817/1000000)), ((62491/500000),(473491/1000000)), ((847483/1000000),1), ((6961/40000),(31657/55000)), ((118499/500000),(269783/500000)), ((226179/250000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(381633/1000000)⟩, ⟨13,9,false,(254087/500000)⟩, ⟨14,7,true,(50957/200000)⟩, ⟨15,9,false,(473491/1000000)⟩, ⟨16,6,true,(71213/500000)⟩, ⟨17,6,false,(429397/1000000)⟩, ⟨18,8,false,(778817/1000000)⟩, ⟨19,8,true,(80511/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62491/500000),(124761/250000)), ((31/251),(98827/200000)), ((286963/500000),(431673/500000)), ((23343/55000),(851521/1000000)), ((286963/500000),(431673/500000)), ((723977/1000000),(851521/1000000)), ((71213/500000),(429397/1000000)), ((50957/200000),(622083/1000000)), ((80511/200000),(778817/1000000)), ((62491/500000),(473491/1000000)), ((847483/1000000),1), ((6961/40000),(31657/55000)), ((118499/500000),(269783/500000)), ((226179/250000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(854573/1000000)⟩, ⟨21,2,true,(286963/500000)⟩, ⟨21,4,false,(86761/100000)⟩, ⟨22,0,true,(62491/500000)⟩, ⟨23,2,false,(431673/500000)⟩, ⟨24,4,false,(431673/500000)⟩, ⟨25,3,false,(851521/1000000)⟩, ⟨26,5,false,(851521/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((67067/500000),(124761/250000)), ((129637/1000000),(98827/200000)), ((286963/500000),(431673/500000)), ((426607/1000000),(851521/1000000)), ((286963/500000),(431673/500000)), ((723977/1000000),(851521/1000000)), ((71213/500000),(429397/1000000)), ((290519/1000000),(622083/1000000)), ((80511/200000),(778817/1000000)), ((62491/500000),(473491/1000000)), ((847483/1000000),1), ((118241/500000),(31657/55000)), ((118499/500000),(263209/500000)), ((226179/250000),1)]
def cutGroup4 : List Cut := [⟨26,12,false,(263209/500000)⟩, ⟨27,1,true,(32001/250000)⟩, ⟨28,3,true,(426607/1000000)⟩, ⟨29,7,true,(290519/1000000)⟩, ⟨30,0,true,(126471/1000000)⟩, ⟨31,0,true,(67067/500000)⟩, ⟨32,1,true,(129637/1000000)⟩, ⟨0,11,true,(118241/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((67067/500000),(468323/1000000)), ((129637/1000000),(469773/1000000)), ((286963/500000),(848791/1000000)), ((454753/1000000),(851521/1000000)), ((584819/1000000),(431673/500000)), ((725023/1000000),(851521/1000000)), ((71213/500000),(429397/1000000)), ((290519/1000000),(622083/1000000)), ((80511/200000),(778817/1000000)), ((62491/500000),(473491/1000000)), ((870703/1000000),1), ((118241/500000),(31657/55000)), ((246609/1000000),(263209/500000)), ((226179/250000),1)]
def cutGroup5 : List Cut := [⟨1,0,false,(468323/1000000)⟩, ⟨2,1,false,(469773/1000000)⟩, ⟨3,5,true,(725023/1000000)⟩, ⟨3,10,true,(870703/1000000)⟩, ⟨4,12,true,(246609/1000000)⟩, ⟨5,2,false,(848791/1000000)⟩, ⟨5,3,true,(454753/1000000)⟩, ⟨6,4,true,(584819/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67067/500000),(468323/1000000)), ((129637/1000000),(469773/1000000)), ((286963/500000),(848791/1000000)), ((454753/1000000),(851521/1000000)), ((584819/1000000),(431673/500000)), ((725023/1000000),(849207/1000000)), ((18499/125000),(429397/1000000)), ((290519/1000000),(74643/125000)), ((80511/200000),(778817/1000000)), ((64659/500000),(229429/500000)), ((870703/1000000),1), ((118241/500000),(31657/55000)), ((246609/1000000),(32821/62500)), ((113911/125000),1)]
def cutGroup6 : List Cut := [⟨6,5,false,(849207/1000000)⟩, ⟨6,12,false,(32821/62500)⟩, ⟨6,13,true,(113911/125000)⟩, ⟨9,7,false,(74643/125000)⟩, ⟨10,9,true,(64659/500000)⟩, ⟨13,9,false,(14601/31250)⟩, ⟨15,9,false,(229429/500000)⟩, ⟨16,6,true,(18499/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67067/500000),(468323/1000000)), ((129637/1000000),(469773/1000000)), ((584819/1000000),(42411/50000)), ((454753/1000000),(849207/1000000)), ((584819/1000000),(848791/1000000)), ((725023/1000000),(849207/1000000)), ((18499/125000),(409833/1000000)), ((290519/1000000),(74643/125000)), ((25579/62500),(76247/100000)), ((18343/125000),(229429/500000)), ((870703/1000000),1), ((118241/500000),(31657/55000)), ((246609/1000000),(32821/62500)), ((113911/125000),1)]
def cutGroup7 : List Cut := [⟨17,6,false,(409833/1000000)⟩, ⟨18,8,false,(76247/100000)⟩, ⟨19,8,true,(25579/62500)⟩, ⟨33,9,true,(18343/125000)⟩, ⟨20,3,false,(849207/1000000)⟩, ⟨21,2,true,(584819/1000000)⟩, ⟨21,4,false,(848791/1000000)⟩, ⟨23,2,false,(42411/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((154417/1000000),(468323/1000000)), ((130749/1000000),(469773/1000000)), ((584819/1000000),(42411/50000)), ((1439/3125),(105677/125000)), ((584819/1000000),(42411/50000)), ((725023/1000000),(105677/125000)), ((18499/125000),(409833/1000000)), ((6139/20000),(74643/125000)), ((25579/62500),(76247/100000)), ((18343/125000),(229429/500000)), ((870703/1000000),1), ((118241/500000),(31657/55000)), ((246609/1000000),(51001/100000)), ((113911/125000),1)]
def cutGroup8 : List Cut := [⟨23,3,true,(1439/3125)⟩, ⟨24,4,false,(42411/50000)⟩, ⟨25,3,false,(105677/125000)⟩, ⟨26,5,false,(105677/125000)⟩, ⟨26,12,false,(51001/100000)⟩, ⟨27,1,true,(130749/1000000)⟩, ⟨29,7,true,(6139/20000)⟩, ⟨31,0,true,(154417/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((154417/1000000),(56923/125000)), ((134587/1000000),(90361/200000)), ((584819/1000000),(840271/1000000)), ((1439/3125),(105677/125000)), ((584819/1000000),(42411/50000)), ((725877/1000000),(105677/125000)), ((18499/125000),(409833/1000000)), ((6139/20000),(74643/125000)), ((25579/62500),(76247/100000)), ((18343/125000),(229429/500000)), ((438817/500000),1), ((131591/500000),(31657/55000)), ((253657/1000000),(51001/100000)), ((113911/125000),1)]
def cutGroup9 : List Cut := [⟨32,1,true,(134587/1000000)⟩, ⟨0,11,true,(131591/500000)⟩, ⟨1,0,false,(56923/125000)⟩, ⟨2,1,false,(90361/200000)⟩, ⟨3,5,true,(725877/1000000)⟩, ⟨3,10,true,(438817/500000)⟩, ⟨4,12,true,(253657/1000000)⟩, ⟨5,2,false,(840271/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((154417/1000000),(56923/125000)), ((134587/1000000),(90361/200000)), ((584819/1000000),(840271/1000000)), ((24359/50000),(105677/125000)), ((14823/25000),(42411/50000)), ((725877/1000000),(843583/1000000)), ((18499/125000),(409833/1000000)), ((6139/20000),(58433/100000)), ((25579/62500),(76247/100000)), ((18343/125000),(28377/62500)), ((438817/500000),1), ((131591/500000),(31657/55000)), ((253657/1000000),(508957/1000000)), ((917493/1000000),1)]
def cutGroup10 : List Cut := [⟨5,3,true,(24359/50000)⟩, ⟨6,4,true,(14823/25000)⟩, ⟨6,5,false,(843583/1000000)⟩, ⟨6,12,false,(508957/1000000)⟩, ⟨6,13,true,(917493/1000000)⟩, ⟨9,7,false,(58433/100000)⟩, ⟨13,9,false,(457469/1000000)⟩, ⟨15,9,false,(28377/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((154417/1000000),(56923/125000)), ((134587/1000000),(90361/200000)), ((14823/25000),(840271/1000000)), ((24359/50000),(843583/1000000)), ((14823/25000),(840271/1000000)), ((725877/1000000),(843583/1000000)), ((30321/200000),(392201/1000000)), ((6139/20000),(58433/100000)), ((103539/250000),(750881/1000000)), ((165937/1000000),(28377/62500)), ((438817/500000),1), ((131591/500000),(31657/55000)), ((253657/1000000),(508957/1000000)), ((917493/1000000),1)]
def cutGroup11 : List Cut := [⟨16,6,true,(30321/200000)⟩, ⟨17,6,false,(392201/1000000)⟩, ⟨18,8,false,(750881/1000000)⟩, ⟨19,8,true,(103539/250000)⟩, ⟨33,9,true,(165937/1000000)⟩, ⟨20,3,false,(843583/1000000)⟩, ⟨21,2,true,(14823/25000)⟩, ⟨21,4,false,(840271/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((154417/1000000),(56923/125000)), ((33847/250000),(90361/200000)), ((14823/25000),(419883/500000)), ((245819/500000),(419883/500000)), ((14823/25000),(419883/500000)), ((725877/1000000),(841327/1000000)), ((30321/200000),(392201/1000000)), ((6139/20000),(58433/100000)), ((103539/250000),(750881/1000000)), ((165937/1000000),(28377/62500)), ((438817/500000),1), ((131591/500000),(31657/55000)), ((253657/1000000),(500503/1000000)), ((917493/1000000),1)]
def cutGroup12 : List Cut := [⟨23,2,false,(419883/500000)⟩, ⟨23,3,true,(245819/500000)⟩, ⟨24,4,false,(419883/500000)⟩, ⟨25,3,false,(841327/1000000)⟩, ⟨26,5,false,(841327/1000000)⟩, ⟨26,12,false,(500503/1000000)⟩, ⟨27,1,true,(33847/250000)⟩, ⟨34,3,false,(419883/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨29,7,true,(161283/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hCFQ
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-49298391429/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-166074297511/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-31615804317/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21648023031/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-251917681849/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1867482823/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-200719/1000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((14083271323/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-49678229961/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-95959385441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-34966381713/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-124872655927/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-111944723779/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19528112527/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-117235186067/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((36150128267/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb20 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,0) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((78559529003/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (391360322217/1000000000000)⟩, ⟨145, false, (235414474037/500000000000)⟩, ⟨139, false, (593502791349/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨135, false, (419883/500000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨245, false, (79958985323/125000000000)⟩, ⟨123, false, (296306114803/500000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (111944723779/550000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨157, true, (68678005647/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (50862517801/500000000000)⟩, ⟨456, true, (13831959699/100000000000)⟩, ⟨145, true, (3989963703/25000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264585525963/500000000000)⟩, ⟨345, true, (80117/500000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (8859051883/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (391360322217/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((391360322217/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (235414474037/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((235414474037/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (593502791349/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((593502791349/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (188034375869/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((188034375869/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (10177/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((10177/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (419883/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((419883/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (10177/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((10177/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (201337072831/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((201337072831/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (778207064247/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((778207064247/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (403233232689/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((403233232689/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (210278914833/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((210278914833/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (79958985323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((79958985323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (296306114803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((296306114803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (68691/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((68691/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (3905470281/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((3905470281/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (68691/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((68691/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (16140948117/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((16140948117/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (47808925397/85937500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((47808925397/85937500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (28842183153/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((28842183153/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (419883/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((419883/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (17520592899/34375000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((17520592899/34375000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (6206987451/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((6206987451/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (78559529003/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((78559529003/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (62904970951/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((62904970951/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (111944723779/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-111944723779/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1632523490871/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1632523490871/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (68678005647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-68678005647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (50862517801/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-50862517801/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (13831959699/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-13831959699/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (3989963703/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-3989963703/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (14823/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-14823/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (264585525963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-264585525963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (80117/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-80117/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (116874988891/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-116874988891/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (8859051883/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8859051883/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(1,[124, 278]), (-1,[247, 128]), (-1,[248, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [[(-1,[234, 78]), (1,[347, 28]), (-1,[247, 38]), (-1,[237, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 2 4 1 7
def clause : Clause := [[(-1,[124, 78]), (1,[147, 28]), (-1,[127, 48]), (-1,[247, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (-1,[167, 28]), (1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(-1,[124, 678]), (-1,[148, 267]), (1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(-1,[345, 678]), (-1,[458, 367]), (1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 1 0 4 7 8
def clause : Clause := [[(1,[47, 128]), (-1,[478, 12]), (-1,[78, 124]), (-1,[48, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,1,6,8⟩
def clause : Clause := [[(-1,[127, 678]), (1,[267, 178]), (-1,[278, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (-1,[158, 367]), (1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (-1,[67, 234]), (1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 4 1 6 7 8
def clause : Clause := [[(-1,[167, 248]), (-1,[678, 124]), (1,[178, 246]), (-1,[168, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (1,[567, 134]), (-1,[467, 135]), (-1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(-1,[46, 678]), (-1,[67, 468]), (1,[68, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [[(1,[37, 467]), (-1,[47, 367]), (-1,[67, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (-1,[267, 478]), (1,[278, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 6 0 1 7 8
def clause : Clause := [[(-1,[17, 468]), (-1,[178, 46]), (-1,[78, 146]), (1,[18, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (1,[268, 347]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (-1,[47]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨8,0,2,6,7⟩
def clause : Clause := [[(1,[28, 678]), (-1,[68, 278]), (-1,[78, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(1,[18, 678]), (-1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨8,2,1,6,7⟩
def clause : Clause := [[(-1,[128, 678]), (1,[268, 178]), (-1,[278, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause]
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
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.1
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 25], ⟨467, false, (120633/500000)⟩⟩, ⟨.polynomial 1, [20, 71, 68], ⟨356, false, (326883/500000)⟩⟩, ⟨.polynomial 2, [70, 69, 35], ⟨45, true, (324319/1000000)⟩⟩, ⟨.polynomial 3, [70, 63, 29], ⟨58, true, (77907/200000)⟩⟩, ⟨.polynomial 4, [58, 55, 36], ⟨245, true, (11509/40000)⟩⟩, ⟨.polynomial 5, [15, 59, 54], ⟨147, false, (117279/250000)⟩⟩, ⟨.polynomial 6, [13, 55, 51], ⟨178, false, (433349/1000000)⟩⟩, ⟨.polynomial 7, [79, 74, 78, 75, 23], ⟨36, true, (151009/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (151009/1000000)⟩, ⟨178, false, (433349/1000000)⟩, ⟨147, false, (117279/250000)⟩, ⟨245, true, (11509/40000)⟩, ⟨58, true, (77907/200000)⟩, ⟨45, true, (324319/1000000)⟩, ⟨356, false, (326883/500000)⟩, ⟨467, false, (120633/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 61, 64, 63, 15], ⟨234, true, (2809/25000)⟩⟩, ⟨.polynomial 9, [63, 57, 62, 58, 19], ⟨278, true, (53791/500000)⟩⟩, ⟨.polynomial 10, [81, 46, 2, 50, 8], ⟨37, true, (30051/250000)⟩⟩, ⟨.polynomial 11, [83, 42, 8, 53, 17], ⟨48, true, (19381/125000)⟩⟩, ⟨.polynomial 12, [55, 43, 54, 46, 18], ⟨148, true, (157353/1000000)⟩⟩, ⟨.polynomial 13, [57, 40, 54, 43, 14], ⟨359, true, (29753/200000)⟩⟩, ⟨.polynomial 14, [69, 53, 64, 57, 26], ⟨146, true, (38391/200000)⟩⟩, ⟨.polynomial 15, [67, 54, 65, 56, 27], ⟨156, true, (83207/500000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (83207/500000)⟩, ⟨146, true, (38391/200000)⟩, ⟨359, true, (29753/200000)⟩, ⟨148, true, (157353/1000000)⟩, ⟨48, true, (19381/125000)⟩, ⟨37, true, (30051/250000)⟩, ⟨278, true, (53791/500000)⟩, ⟨234, true, (2809/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 53, 64, 55, 28], ⟨168, true, (30539/200000)⟩⟩, ⟨.polynomial 17, [81, 7, 76, 66, 10], ⟨27, true, (129139/1000000)⟩⟩, ⟨.polynomial 18, [74, 5, 66, 60, 21], ⟨248, true, (57897/500000)⟩⟩, ⟨.polynomial 19, [61, 45, 54, 50, 23], ⟨468, true, (55119/500000)⟩⟩, ⟨.polynomial 20, [78, 88, 59, 95, 70, 92, 35], ⟨236, true, (123523/1000000)⟩⟩, ⟨.polynomial 21, [8, 94, 69, 89, 2, 86, 31], ⟨68, true, (53467/500000)⟩⟩, ⟨.polynomial 22, [77, 81, 9, 4, 3, 86, 29], ⟨47, true, (9093/62500)⟩⟩, ⟨.polynomial 23, [14, 82, 77, 92, 80, 11, 43], ⟨347, true, (99699/1000000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (99699/1000000)⟩, ⟨47, true, (9093/62500)⟩, ⟨68, true, (53467/500000)⟩, ⟨236, true, (123523/1000000)⟩, ⟨468, true, (55119/500000)⟩, ⟨248, true, (57897/500000)⟩, ⟨27, true, (129139/1000000)⟩, ⟨168, true, (30539/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [19, 83, 75, 12, 78, 20, 44], ⟨457, true, (75933/500000)⟩⟩, ⟨.polynomial 25, [80, 84, 74, 13, 79, 88, 19], ⟨28, true, (57021/200000)⟩⟩, ⟨.polynomial 26, [76, 85, 51, 0, 75, 4, 39], ⟨267, true, (2957/31250)⟩⟩, ⟨.polynomial 27, [68, 73, 54, 6, 13, 77, 29], ⟨256, true, (5423/40000)⟩⟩, ⟨.polynomial 28, [25, 67, 95, 71, 96, 69, 46], ⟨456, true, (233193/1000000)⟩⟩, ⟨.polynomial 29, [96, 67, 90, 70, 95, 68, 47], ⟨567, true, (77783/500000)⟩⟩, ⟨.polynomial 30, [17, 2, 78, 1, 11, 14, 40], ⟨568, true, (120339/500000)⟩⟩, ⟨.polynomial 31, [86, 55, 18, 4, 12, 56, 38], ⟨467, true, (112001/1000000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (112001/1000000)⟩, ⟨568, true, (120339/500000)⟩, ⟨567, true, (77783/500000)⟩, ⟨456, true, (233193/1000000)⟩, ⟨256, true, (5423/40000)⟩, ⟨267, true, (2957/31250)⟩, ⟨28, true, (57021/200000)⟩, ⟨457, true, (75933/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [76, 56, 63, 68, 74, 2, 31], ⟨358, true, (78789/500000)⟩⟩, ⟨.polynomial 33, [15, 10, 87], ⟨24, true, (367627/1000000)⟩⟩, ⟨.polynomial 34, [107, 101, 6], ⟨25, true, (12863/40000)⟩⟩, ⟨.polynomial 35, [17, 94, 25], ⟨28, true, (329721/1000000)⟩⟩, ⟨.polynomial 36, [25, 13, 12], ⟨34, true, (365391/1000000)⟩⟩, ⟨.polynomial 37, [105, 104, 8], ⟨45, true, (419193/1000000)⟩⟩, ⟨.polynomial 38, [106, 103, 23], ⟨14, true, (75591/200000)⟩⟩, ⟨.polynomial 39, [106, 100, 9], ⟨57, true, (170783/500000)⟩⟩]
def state4 : List Endpoint := [⟨57, true, (170783/500000)⟩, ⟨14, true, (75591/200000)⟩, ⟨45, true, (419193/1000000)⟩, ⟨34, true, (365391/1000000)⟩, ⟨28, true, (329721/1000000)⟩, ⟨25, true, (12863/40000)⟩, ⟨24, true, (367627/1000000)⟩, ⟨358, true, (78789/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [105, 18, 23], ⟨18, true, (352629/1000000)⟩⟩, ⟨.polynomial 41, [20, 91, 80], ⟨123, true, (309523/1000000)⟩⟩, ⟨.polynomial 42, [96, 93, 17], ⟨245, true, (168933/500000)⟩⟩, ⟨.polynomial 43, [97, 16, 11], ⟨246, true, (2397/8000)⟩⟩, ⟨.polynomial 44, [94, 17, 69], ⟨127, true, (17539/62500)⟩⟩, ⟨.polynomial 45, [85, 81, 15], ⟨356, true, (170783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [68, 18, 113, 119, 69, 57], ⟨246, false, (135681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [69, 19, 114, 120, 109, 94, 74], ⟨169, true, (120523/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (120523/1000000)⟩, ⟨246, false, (135681/250000)⟩, ⟨356, true, (170783/500000)⟩, ⟨127, true, (17539/62500)⟩, ⟨246, true, (2397/8000)⟩, ⟨245, true, (168933/500000)⟩, ⟨123, true, (309523/1000000)⟩, ⟨18, true, (352629/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨169, true, (120523/1000000)⟩, ⟨246, false, (135681/250000)⟩, ⟨356, true, (170783/500000)⟩, ⟨127, true, (17539/62500)⟩, ⟨246, true, (2397/8000)⟩, ⟨245, true, (168933/500000)⟩, ⟨123, true, (309523/1000000)⟩, ⟨18, true, (352629/1000000)⟩, ⟨57, true, (170783/500000)⟩, ⟨14, true, (75591/200000)⟩, ⟨45, true, (419193/1000000)⟩, ⟨34, true, (365391/1000000)⟩, ⟨28, true, (329721/1000000)⟩, ⟨25, true, (12863/40000)⟩, ⟨24, true, (367627/1000000)⟩, ⟨358, true, (78789/500000)⟩, ⟨568, true, (120339/500000)⟩, ⟨567, true, (77783/500000)⟩, ⟨456, true, (233193/1000000)⟩, ⟨256, true, (5423/40000)⟩, ⟨267, true, (2957/31250)⟩, ⟨347, true, (99699/1000000)⟩, ⟨47, true, (9093/62500)⟩, ⟨68, true, (53467/500000)⟩, ⟨468, true, (55119/500000)⟩, ⟨248, true, (57897/500000)⟩, ⟨27, true, (129139/1000000)⟩, ⟨156, true, (83207/500000)⟩, ⟨146, true, (38391/200000)⟩, ⟨148, true, (157353/1000000)⟩, ⟨48, true, (19381/125000)⟩, ⟨37, true, (30051/250000)⟩, ⟨278, true, (53791/500000)⟩, ⟨36, true, (151009/1000000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨145, false, (235414474037/500000000000)⟩, ⟨139, false, (593502791349/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨135, false, (419883/500000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨157, true, (68678005647/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3989963703/25000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264585525963/500000000000)⟩, ⟨345, true, (80117/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 40, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 96, 98, 99, 100, 102, 103, 104, 105, 107, 109, 110, 112, 113, 115, 116, 119, 122, 124] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [52, 32, 81, 26, 53, 45], ⟨17, false, (473213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [53, 33, 82, 27, 11, 6, 62], ⟨457, true, (206529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [54, 34, 83, 28, 11, 80, 31], ⟨147, true, (150917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [55, 35, 84, 29, 90, 7, 27], ⟨467, true, (135069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [56, 36, 85, 30, 11, 77], ⟨178, true, (10053/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [56, 7, 91, 38, 54, 43], ⟨368, false, (3743/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 73, 14, 37, 36, 75, 67], ⟨478, true, (99871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [55, 25, 93, 94, 21, 20], ⟨26, true, (3971/40000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (3971/40000)⟩, ⟨478, true, (99871/1000000)⟩, ⟨368, false, (3743/8000)⟩, ⟨178, true, (10053/50000)⟩, ⟨467, true, (135069/1000000)⟩, ⟨147, true, (150917/500000)⟩, ⟨457, true, (206529/1000000)⟩, ⟨17, false, (473213/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [56, 26, 94, 95, 19, 96], ⟨36, true, (76299/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [57, 27, 95, 96, 60, 80], ⟨356, false, (14369/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [57, 38, 95, 97, 91, 3, 5], ⟨678, true, (1357/12500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [10, 67, 93, 96, 101, 17, 91], ⟨236, true, (135553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [56, 9, 15, 89, 67, 21], ⟨47, false, (76959/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [57, 10, 16, 90, 57], ⟨127, false, (223141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [58, 11, 17, 91, 39, 87], ⟨278, true, (57683/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [16, 11, 35, 92, 94, 84, 78], ⟨378, true, (15609/125000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (15609/125000)⟩, ⟨278, true, (57683/500000)⟩, ⟨127, false, (223141/500000)⟩, ⟨47, false, (76959/250000)⟩, ⟨236, true, (135553/1000000)⟩, ⟨678, true, (1357/12500)⟩, ⟨356, false, (14369/25000)⟩, ⟨36, true, (76299/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [2, 72, 36, 90, 89, 11], ⟨168, true, (4663/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 76, 82, 84, 86, 78, 46], ⟨478, true, (50063/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [8, 35, 82, 85, 106, 9], ⟨37, true, (27397/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [13, 8, 3, 83, 109, 11, 31], ⟨27, true, (4429/31250)⟩⟩, ⟨.polynomial 0, [16, 76], ⟨124, true, (734919/1000000)⟩⟩, ⟨.polynomial 46, [77, 10], ⟨128, true, (70841/100000)⟩⟩, ⟨.polynomial 47, [2, 44, 99], ⟨24, true, (47527/125000)⟩⟩, ⟨.polynomial 48, [15, 109, 42], ⟨25, true, (6557/20000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (6557/20000)⟩, ⟨24, true, (47527/125000)⟩, ⟨128, true, (70841/100000)⟩, ⟨124, true, (734919/1000000)⟩, ⟨27, true, (4429/31250)⟩, ⟨37, true, (27397/200000)⟩, ⟨478, true, (50063/500000)⟩, ⟨168, true, (4663/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨25, true, (6557/20000)⟩, ⟨24, true, (47527/125000)⟩, ⟨128, true, (70841/100000)⟩, ⟨124, true, (734919/1000000)⟩, ⟨27, true, (4429/31250)⟩, ⟨37, true, (27397/200000)⟩, ⟨478, true, (50063/500000)⟩, ⟨168, true, (4663/25000)⟩, ⟨378, true, (15609/125000)⟩, ⟨278, true, (57683/500000)⟩, ⟨127, false, (223141/500000)⟩, ⟨47, false, (76959/250000)⟩, ⟨236, true, (135553/1000000)⟩, ⟨678, true, (1357/12500)⟩, ⟨356, false, (14369/25000)⟩, ⟨36, true, (76299/500000)⟩, ⟨178, true, (10053/50000)⟩, ⟨147, true, (150917/500000)⟩, ⟨457, true, (206529/1000000)⟩, ⟨169, true, (120523/1000000)⟩, ⟨127, true, (17539/62500)⟩, ⟨57, true, (170783/500000)⟩, ⟨45, true, (419193/1000000)⟩, ⟨358, true, (78789/500000)⟩, ⟨568, true, (120339/500000)⟩, ⟨267, true, (2957/31250)⟩, ⟨347, true, (99699/1000000)⟩, ⟨47, true, (9093/62500)⟩, ⟨68, true, (53467/500000)⟩, ⟨248, true, (57897/500000)⟩, ⟨156, true, (83207/500000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨145, false, (235414474037/500000000000)⟩, ⟨139, false, (593502791349/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3989963703/25000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264585525963/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 24, 27, 32, 34, 39, 40, 44, 45, 46, 47, 49, 51, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [4, 71, 9], ⟨28, true, (175047/500000)⟩⟩, ⟨.polynomial 50, [6, 28, 27], ⟨34, true, (95543/250000)⟩⟩, ⟨.polynomial 51, [17, 77, 62], ⟨13, true, (169299/500000)⟩⟩, ⟨.polynomial 52, [8, 74, 11], ⟨38, true, (354857/1000000)⟩⟩, ⟨.polynomial 53, [79, 32, 11], ⟨18, true, (193227/500000)⟩⟩, ⟨.polynomial 54, [17, 71, 65], ⟨123, true, (321553/1000000)⟩⟩, ⟨.polynomial 4, [75, 73, 24], ⟨245, true, (392529/1000000)⟩⟩, ⟨.polynomial 55, [73, 72, 26], ⟨129, true, (306523/1000000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (306523/1000000)⟩, ⟨245, true, (392529/1000000)⟩, ⟨123, true, (321553/1000000)⟩, ⟨18, true, (193227/500000)⟩, ⟨38, true, (354857/1000000)⟩, ⟨13, true, (169299/500000)⟩, ⟨34, true, (95543/250000)⟩, ⟨28, true, (175047/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [33, 17, 21], ⟨268, true, (6371/20000)⟩⟩, ⟨.polynomial 57, [68, 17, 25], ⟨138, true, (104733/250000)⟩⟩, ⟨.polynomial 58, [68, 18, 23], ⟨368, true, (10201/31250)⟩⟩, ⟨.polynomial 59, [12, 87, 11, 88, 55], ⟨26, true, (12749/125000)⟩⟩, ⟨.polynomial 7, [10, 88, 90, 89, 56], ⟨36, true, (31003/200000)⟩⟩, ⟨.polynomial 8, [7, 42, 83, 16, 50], ⟨234, true, (1311/10000)⟩⟩, ⟨.polynomial 9, [83, 16, 43, 34, 54], ⟨278, true, (116959/1000000)⟩⟩, ⟨.polynomial 10, [93, 73, 2, 76, 29], ⟨37, true, (4293/31250)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (4293/31250)⟩, ⟨278, true, (116959/1000000)⟩, ⟨234, true, (1311/10000)⟩, ⟨36, true, (31003/200000)⟩, ⟨26, true, (12749/125000)⟩, ⟨368, true, (10201/31250)⟩, ⟨138, true, (104733/250000)⟩, ⟨268, true, (6371/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [14, 72, 38, 79, 52], ⟨48, true, (45769/250000)⟩⟩, ⟨.polynomial 60, [3, 73, 10, 80, 53], ⟨248, true, (59813/500000)⟩⟩, ⟨.polynomial 61, [96, 74, 40, 41, 60], ⟨345, true, (83599/500000)⟩⟩, ⟨.polynomial 13, [0, 72, 81, 74, 51], ⟨359, true, (150141/1000000)⟩⟩, ⟨.polynomial 62, [23, 73, 12, 77, 58], ⟨149, true, (15069/100000)⟩⟩, ⟨.polynomial 63, [24, 73, 87, 38, 31], ⟨146, true, (216047/1000000)⟩⟩, ⟨.polynomial 64, [88, 38, 24, 74, 32], ⟨168, true, (189523/1000000)⟩⟩, ⟨.polynomial 65, [86, 77, 13, 79, 58], ⟨148, true, (81759/500000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (81759/500000)⟩, ⟨168, true, (189523/1000000)⟩, ⟨146, true, (216047/1000000)⟩, ⟨149, true, (15069/100000)⟩, ⟨359, true, (150141/1000000)⟩, ⟨345, true, (83599/500000)⟩, ⟨248, true, (59813/500000)⟩, ⟨48, true, (45769/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [87, 48, 13, 80, 59], ⟨468, true, (129559/1000000)⟩⟩, ⟨.polynomial 66, [28, 21, 1, 105, 7, 22, 62], ⟨34, true, (393001/1000000)⟩⟩, ⟨.polynomial 20, [20, 103, 86, 27, 92, 0, 69], ⟨236, true, (148219/1000000)⟩⟩, ⟨.polynomial 67, [8, 98, 83, 11, 90, 48, 38], ⟨358, true, (48801/250000)⟩⟩, ⟨.polynomial 25, [31, 99, 48, 11, 97, 23, 76], ⟨147, true, (305407/1000000)⟩⟩, ⟨.polynomial 68, [106, 31, 4, 108, 12, 95, 69], ⟨68, true, (56447/500000)⟩⟩, ⟨.polynomial 69, [36, 109, 101, 33, 13, 50, 67], ⟨47, true, (80111/500000)⟩⟩, ⟨.polynomial 27, [93, 96, 84, 4, 11, 97, 64], ⟨256, true, (6983/50000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (6983/50000)⟩, ⟨47, true, (80111/500000)⟩, ⟨68, true, (56447/500000)⟩, ⟨147, true, (305407/1000000)⟩, ⟨358, true, (48801/250000)⟩, ⟨236, true, (148219/1000000)⟩, ⟨34, true, (393001/1000000)⟩, ⟨468, true, (129559/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨256, true, (6983/50000)⟩, ⟨47, true, (80111/500000)⟩, ⟨68, true, (56447/500000)⟩, ⟨147, true, (305407/1000000)⟩, ⟨358, true, (48801/250000)⟩, ⟨236, true, (148219/1000000)⟩, ⟨468, true, (129559/1000000)⟩, ⟨148, true, (81759/500000)⟩, ⟨168, true, (189523/1000000)⟩, ⟨146, true, (216047/1000000)⟩, ⟨149, true, (15069/100000)⟩, ⟨345, true, (83599/500000)⟩, ⟨248, true, (59813/500000)⟩, ⟨48, true, (45769/250000)⟩, ⟨37, true, (4293/31250)⟩, ⟨278, true, (116959/1000000)⟩, ⟨36, true, (31003/200000)⟩, ⟨26, true, (12749/125000)⟩, ⟨368, true, (10201/31250)⟩, ⟨138, true, (104733/250000)⟩, ⟨268, true, (6371/20000)⟩, ⟨129, true, (306523/1000000)⟩, ⟨245, true, (392529/1000000)⟩, ⟨123, true, (321553/1000000)⟩, ⟨13, true, (169299/500000)⟩, ⟨28, true, (175047/500000)⟩, ⟨128, true, (70841/100000)⟩, ⟨124, true, (734919/1000000)⟩, ⟨478, true, (50063/500000)⟩, ⟨678, true, (1357/12500)⟩, ⟨57, true, (170783/500000)⟩, ⟨45, true, (419193/1000000)⟩, ⟨156, true, (83207/500000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264585525963/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 34, 35, 38, 45, 53, 54, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [15, 24, 70, 23, 25, 58, 34], ⟨27, true, (14927/100000)⟩⟩, ⟨.polynomial 28, [32, 60, 76, 64, 77, 62, 47], ⟨456, true, (248489/1000000)⟩⟩, ⟨.polynomial 29, [77, 60, 73, 63, 32, 61, 48], ⟨567, true, (165653/1000000)⟩⟩, ⟨.polynomial 71, [32, 26, 18, 62, 23, 61, 37], ⟨267, true, (110287/1000000)⟩⟩, ⟨.polynomial 72, [27, 32, 23, 72, 73, 7, 41], ⟨347, true, (61811/500000)⟩⟩, ⟨.polynomial 31, [32, 34, 12, 1, 17, 57, 42], ⟨467, true, (135273/1000000)⟩⟩, ⟨.polynomial 33, [5, 7, 74], ⟨24, true, (100623/250000)⟩⟩, ⟨.polynomial 34, [24, 82, 7], ⟨25, true, (83663/250000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (83663/250000)⟩, ⟨24, true, (100623/250000)⟩, ⟨467, true, (135273/1000000)⟩, ⟨347, true, (61811/500000)⟩, ⟨267, true, (110287/1000000)⟩, ⟨567, true, (165653/1000000)⟩, ⟨456, true, (248489/1000000)⟩, ⟨27, true, (14927/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [22, 9, 3], ⟨34, true, (21061/50000)⟩⟩, ⟨.polynomial 37, [85, 84, 7], ⟨45, true, (434489/1000000)⟩⟩, ⟨.polynomial 38, [86, 84, 19], ⟨14, true, (402047/1000000)⟩⟩, ⟨.polynomial 39, [86, 82, 8], ⟨57, true, (351653/1000000)⟩⟩, ⟨.polynomial 40, [86, 14, 20], ⟨18, true, (395417/1000000)⟩⟩, ⟨.polynomial 41, [18, 78, 72], ⟨123, true, (334219/1000000)⟩⟩, ⟨.polynomial 73, [54, 79, 23], ⟨246, false, (532069/1000000)⟩⟩, ⟨.polynomial 43, [83, 11, 9], ⟨246, true, (1058/3125)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (1058/3125)⟩, ⟨246, false, (532069/1000000)⟩, ⟨123, true, (334219/1000000)⟩, ⟨18, true, (395417/1000000)⟩, ⟨57, true, (351653/1000000)⟩, ⟨14, true, (402047/1000000)⟩, ⟨45, true, (434489/1000000)⟩, ⟨34, true, (21061/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [81, 12, 68], ⟨127, true, (296287/1000000)⟩⟩, ⟨.polynomial 74, [13, 32, 46], ⟨268, true, (167903/500000)⟩⟩, ⟨.polynomial 45, [78, 75, 15], ⟨356, true, (351653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [69, 19, 94, 36, 91, 40, 72], ⟨169, true, (31149/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [68, 35, 90, 19, 10, 42, 76], ⟨457, true, (113007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [69, 36, 91, 20, 10, 48, 28], ⟨147, true, (322513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [70, 37, 92, 21, 98, 6, 28], ⟨467, true, (4641/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [71, 38, 93, 22, 10, 49], ⟨178, true, (43999/200000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (43999/200000)⟩, ⟨467, true, (4641/31250)⟩, ⟨147, true, (322513/1000000)⟩, ⟨457, true, (113007/500000)⟩, ⟨169, true, (31149/250000)⟩, ⟨356, true, (351653/1000000)⟩, ⟨268, true, (167903/500000)⟩, ⟨127, true, (296287/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [71, 5, 99, 40, 69, 59], ⟨368, false, (116791/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 85, 13, 39, 38, 87, 81], ⟨478, true, (4119/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [70, 24, 101, 102, 19, 18], ⟨26, true, (5309/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [71, 25, 102, 103, 18, 104], ⟨36, true, (502/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [72, 26, 103, 104, 75, 39], ⟨356, false, (573757/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [72, 38, 103, 105, 99, 3, 5], ⟨678, true, (13943/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [70, 39, 95, 14, 67, 37], ⟨168, false, (374061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [71, 9, 14, 99, 24, 109], ⟨27, true, (76031/500000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (76031/500000)⟩, ⟨168, false, (374061/1000000)⟩, ⟨678, true, (13943/125000)⟩, ⟨356, false, (573757/1000000)⟩, ⟨36, true, (502/3125)⟩, ⟨26, true, (5309/50000)⟩, ⟨478, true, (4119/40000)⟩, ⟨368, false, (116791/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨27, true, (76031/500000)⟩, ⟨168, false, (374061/1000000)⟩, ⟨678, true, (13943/125000)⟩, ⟨356, false, (573757/1000000)⟩, ⟨36, true, (502/3125)⟩, ⟨26, true, (5309/50000)⟩, ⟨478, true, (4119/40000)⟩, ⟨368, false, (116791/250000)⟩, ⟨178, true, (43999/200000)⟩, ⟨467, true, (4641/31250)⟩, ⟨147, true, (322513/1000000)⟩, ⟨457, true, (113007/500000)⟩, ⟨169, true, (31149/250000)⟩, ⟨268, true, (167903/500000)⟩, ⟨127, true, (296287/1000000)⟩, ⟨246, false, (532069/1000000)⟩, ⟨123, true, (334219/1000000)⟩, ⟨57, true, (351653/1000000)⟩, ⟨14, true, (402047/1000000)⟩, ⟨45, true, (434489/1000000)⟩, ⟨347, true, (61811/500000)⟩, ⟨267, true, (110287/1000000)⟩, ⟨567, true, (165653/1000000)⟩, ⟨456, true, (248489/1000000)⟩, ⟨256, true, (6983/50000)⟩, ⟨47, true, (80111/500000)⟩, ⟨68, true, (56447/500000)⟩, ⟨358, true, (48801/250000)⟩, ⟨148, true, (81759/500000)⟩, ⟨149, true, (15069/100000)⟩, ⟨248, true, (59813/500000)⟩, ⟨368, true, (10201/31250)⟩, ⟨128, true, (70841/100000)⟩, ⟨156, true, (83207/500000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 27, 28, 29, 30, 32, 33, 34, 36, 39, 42, 44, 50, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [41, 10, 14, 68, 52, 18], ⟨47, false, (293459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [42, 11, 15, 69, 42], ⟨127, false, (425603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [43, 12, 16, 70, 32, 34], ⟨278, true, (24093/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [44, 13, 17, 71, 41, 31], ⟨178, false, (46877/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [19, 13, 25, 72, 73, 67, 35], ⟨378, true, (133801/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [3, 58, 26, 70, 37, 13], ⟨168, true, (202869/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [44, 0, 19, 71, 22, 75], ⟨236, true, (75049/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 29, 65, 68, 84, 11], ⟨37, true, (4329/31250)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (4329/31250)⟩, ⟨236, true, (75049/500000)⟩, ⟨168, true, (202869/1000000)⟩, ⟨378, true, (133801/1000000)⟩, ⟨178, false, (46877/125000)⟩, ⟨278, true, (24093/200000)⟩, ⟨127, false, (425603/1000000)⟩, ⟨47, false, (293459/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 5,1, false⟩, [15, 10, 3, 66, 70, 41, 63], ⟨157, true, (294211/1000000)⟩⟩, ⟨.polynomial 0, [18, 62], ⟨124, true, (374181/500000)⟩⟩, ⟨.polynomial 46, [63, 12], ⟨128, true, (355697/500000)⟩⟩, ⟨.polynomial 47, [11, 36, 79], ⟨24, true, (101321/250000)⟩⟩, ⟨.polynomial 48, [17, 87, 36], ⟨25, true, (8471/25000)⟩⟩, ⟨.polynomial 50, [5, 38, 33], ⟨34, true, (105593/250000)⟩⟩, ⟨.polynomial 53, [88, 40, 8], ⟨18, true, (408763/1000000)⟩⟩, ⟨.polynomial 54, [8, 80, 75], ⟨123, true, (168049/500000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (168049/500000)⟩, ⟨18, true, (408763/1000000)⟩, ⟨34, true, (105593/250000)⟩, ⟨25, true, (8471/25000)⟩, ⟨24, true, (101321/250000)⟩, ⟨128, true, (355697/500000)⟩, ⟨124, true, (374181/500000)⟩, ⟨157, true, (294211/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [84, 82, 27], ⟨245, true, (206007/500000)⟩⟩, ⟨.polynomial 75, [85, 38, 26], ⟨246, true, (351799/1000000)⟩⟩, ⟨.polynomial 55, [83, 82, 30], ⟨129, true, (77649/250000)⟩⟩, ⟨.polynomial 56, [40, 16, 21], ⟨268, true, (42787/125000)⟩⟩, ⟨.polynomial 76, [40, 79, 30], ⟨134, true, (107827/200000)⟩⟩, ⟨.polynomial 77, [41, 79, 30], ⟨346, true, (182567/500000)⟩⟩, ⟨.polynomial 57, [81, 17, 30], ⟨138, true, (111699/250000)⟩⟩, ⟨.polynomial 58, [81, 18, 25], ⟨368, true, (67669/200000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (67669/200000)⟩, ⟨138, true, (111699/250000)⟩, ⟨346, true, (182567/500000)⟩, ⟨134, true, (107827/200000)⟩, ⟨268, true, (42787/125000)⟩, ⟨129, true, (77649/250000)⟩, ⟨246, true, (351799/1000000)⟩, ⟨245, true, (206007/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [12, 99, 11, 100, 69], ⟨26, true, (53593/500000)⟩⟩, ⟨.polynomial 7, [11, 100, 102, 101, 70], ⟨36, true, (80403/500000)⟩⟩, ⟨.polynomial 8, [10, 56, 95, 16, 64], ⟨234, true, (136343/1000000)⟩⟩, ⟨.polynomial 9, [95, 16, 57, 41, 68], ⟨278, true, (24159/200000)⟩⟩, ⟨.polynomial 10, [105, 86, 2, 89, 31], ⟨37, true, (27711/200000)⟩⟩, ⟨.polynomial 11, [15, 86, 48, 92, 66], ⟨48, true, (39151/200000)⟩⟩, ⟨.polynomial 60, [3, 87, 13, 93, 67], ⟨248, true, (5011/40000)⟩⟩, ⟨.polynomial 78, [14, 60, 21, 87, 71], ⟨145, true, (32657/200000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (32657/200000)⟩, ⟨248, true, (5011/40000)⟩, ⟨48, true, (39151/200000)⟩, ⟨37, true, (27711/200000)⟩, ⟨278, true, (24159/200000)⟩, ⟨234, true, (136343/1000000)⟩, ⟨36, true, (80403/500000)⟩, ⟨26, true, (53593/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨145, true, (32657/200000)⟩, ⟨248, true, (5011/40000)⟩, ⟨48, true, (39151/200000)⟩, ⟨37, true, (27711/200000)⟩, ⟨278, true, (24159/200000)⟩, ⟨36, true, (80403/500000)⟩, ⟨26, true, (53593/500000)⟩, ⟨368, true, (67669/200000)⟩, ⟨138, true, (111699/250000)⟩, ⟨346, true, (182567/500000)⟩, ⟨134, true, (107827/200000)⟩, ⟨268, true, (42787/125000)⟩, ⟨129, true, (77649/250000)⟩, ⟨246, true, (351799/1000000)⟩, ⟨245, true, (206007/500000)⟩, ⟨123, true, (168049/500000)⟩, ⟨18, true, (408763/1000000)⟩, ⟨128, true, (355697/500000)⟩, ⟨124, true, (374181/500000)⟩, ⟨157, true, (294211/1000000)⟩, ⟨178, false, (46877/125000)⟩, ⟨127, false, (425603/1000000)⟩, ⟨47, false, (293459/1000000)⟩, ⟨168, false, (374061/1000000)⟩, ⟨678, true, (13943/125000)⟩, ⟨478, true, (4119/40000)⟩, ⟨178, true, (43999/200000)⟩, ⟨467, true, (4641/31250)⟩, ⟨147, true, (322513/1000000)⟩, ⟨127, true, (296287/1000000)⟩, ⟨57, true, (351653/1000000)⟩, ⟨45, true, (434489/1000000)⟩, ⟨456, true, (248489/1000000)⟩, ⟨358, true, (48801/250000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 28, 30, 31, 33, 34, 38, 40, 41, 42, 46, 49, 51, 55, 59, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 79, [9, 57, 63, 32, 37], ⟨468, true, (70093/500000)⟩⟩, ⟨.polynomial 61, [78, 58, 32, 34, 44], ⟨345, true, (191213/1000000)⟩⟩, ⟨.polynomial 62, [20, 56, 14, 2, 41], ⟨149, true, (154603/1000000)⟩⟩, ⟨.polynomial 63, [21, 56, 68, 31, 24], ⟨146, true, (117/500)⟩⟩, ⟨.polynomial 64, [69, 30, 21, 57, 25], ⟨168, true, (203521/1000000)⟩⟩, ⟨.polynomial 80, [70, 12, 16, 65, 28], ⟨236, true, (84611/500000)⟩⟩, ⟨.polynomial 17, [79, 10, 76, 35, 26], ⟨27, true, (163343/1000000)⟩⟩, ⟨.polynomial 81, [36, 31, 11, 60, 27], ⟨267, true, (59041/500000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (59041/500000)⟩, ⟨27, true, (163343/1000000)⟩, ⟨236, true, (84611/500000)⟩, ⟨168, true, (203521/1000000)⟩, ⟨146, true, (117/500)⟩, ⟨149, true, (154603/1000000)⟩, ⟨345, true, (191213/1000000)⟩, ⟨468, true, (70093/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [71, 63, 16, 65, 44], ⟨148, true, (42471/250000)⟩⟩, ⟨.polynomial 67, [7, 79, 66, 12, 72, 39, 31], ⟨358, true, (53987/250000)⟩⟩, ⟨.polynomial 25, [28, 80, 39, 12, 78, 26, 59], ⟨147, true, (324927/1000000)⟩⟩, ⟨.polynomial 68, [87, 28, 10, 89, 13, 76, 52], ⟨68, true, (115801/1000000)⟩⟩, ⟨.polynomial 69, [37, 90, 82, 30, 14, 41, 50], ⟨47, true, (21291/125000)⟩⟩, ⟨.polynomial 82, [13, 77, 67, 26, 69, 78, 47], ⟨256, true, (289/2000)⟩⟩, ⟨.polynomial 28, [45, 74, 89, 24, 90, 76, 61], ⟨456, true, (252561/1000000)⟩⟩, ⟨.polynomial 29, [90, 74, 86, 77, 45, 75, 62], ⟨567, true, (167279/1000000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (167279/1000000)⟩, ⟨456, true, (252561/1000000)⟩, ⟨256, true, (289/2000)⟩, ⟨47, true, (21291/125000)⟩, ⟨68, true, (115801/1000000)⟩, ⟨147, true, (324927/1000000)⟩, ⟨358, true, (53987/250000)⟩, ⟨148, true, (42471/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [31, 41, 24, 84, 85, 5, 54], ⟨347, true, (132091/1000000)⟩⟩, ⟨.polynomial 33, [10, 4, 85], ⟨24, true, (426671/1000000)⟩⟩, ⟨.polynomial 34, [24, 93, 4], ⟨25, true, (172343/500000)⟩⟩, ⟨.polynomial 36, [22, 6, 2], ⟨34, true, (220487/500000)⟩⟩, ⟨.polynomial 37, [96, 95, 5], ⟨45, true, (438561/1000000)⟩⟩, ⟨.polynomial 38, [97, 95, 17], ⟨14, true, (21/50)⟩⟩, ⟨.polynomial 39, [97, 93, 6], ⟨57, true, (353279/1000000)⟩⟩, ⟨.polynomial 40, [97, 11, 18], ⟨18, true, (206161/500000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (206161/500000)⟩, ⟨57, true, (353279/1000000)⟩, ⟨14, true, (21/50)⟩, ⟨45, true, (438561/1000000)⟩, ⟨34, true, (220487/500000)⟩, ⟨25, true, (172343/500000)⟩, ⟨24, true, (426671/1000000)⟩, ⟨347, true, (132091/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [18, 89, 84], ⟨123, true, (177611/500000)⟩⟩, ⟨.polynomial 73, [66, 90, 21], ⟨246, false, (128529/250000)⟩⟩, ⟨.polynomial 43, [94, 18, 53], ⟨246, true, (179797/500000)⟩⟩, ⟨.polynomial 44, [92, 19, 80], ⟨127, true, (152041/500000)⟩⟩, ⟨.polynomial 45, [89, 86, 12], ⟨356, true, (353279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [80, 15, 104, 35, 101, 41, 83], ⟨169, true, (125199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [79, 34, 100, 23, 9, 44, 87], ⟨457, true, (46621/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [80, 35, 101, 24, 9, 49, 22], ⟨147, true, (41839/125000)⟩⟩]
def state24 : List Endpoint := [⟨147, true, (41839/125000)⟩, ⟨457, true, (46621/200000)⟩, ⟨169, true, (125199/1000000)⟩, ⟨356, true, (353279/1000000)⟩, ⟨127, true, (152041/500000)⟩, ⟨246, true, (179797/500000)⟩, ⟨246, false, (128529/250000)⟩, ⟨123, true, (177611/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [81, 36, 102, 25, 108, 5, 31], ⟨467, true, (31353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [82, 37, 103, 26, 9, 50], ⟨178, true, (113761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [82, 5, 109, 39, 80, 70], ⟨368, false, (233067/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [83, 96, 12, 38, 37, 98, 92], ⟨478, true, (104379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [81, 21, 111, 112, 18, 17], ⟨26, true, (111109/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 22, 112, 113, 17, 114], ⟨36, true, (32697/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [83, 23, 113, 114, 86, 36], ⟨356, false, (285149/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [83, 35, 113, 115, 109, 3, 5], ⟨678, true, (112753/1000000)⟩⟩]
def state25 : List Endpoint := [⟨678, true, (112753/1000000)⟩, ⟨356, false, (285149/500000)⟩, ⟨36, true, (32697/200000)⟩, ⟨26, true, (111109/1000000)⟩, ⟨478, true, (104379/1000000)⟩, ⟨368, false, (233067/500000)⟩, ⟨178, true, (113761/500000)⟩, ⟨467, true, (31353/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨678, true, (112753/1000000)⟩, ⟨356, false, (285149/500000)⟩, ⟨36, true, (32697/200000)⟩, ⟨26, true, (111109/1000000)⟩, ⟨478, true, (104379/1000000)⟩, ⟨368, false, (233067/500000)⟩, ⟨178, true, (113761/500000)⟩, ⟨467, true, (31353/200000)⟩, ⟨147, true, (41839/125000)⟩, ⟨457, true, (46621/200000)⟩, ⟨169, true, (125199/1000000)⟩, ⟨127, true, (152041/500000)⟩, ⟨246, true, (179797/500000)⟩, ⟨246, false, (128529/250000)⟩, ⟨123, true, (177611/500000)⟩, ⟨57, true, (353279/1000000)⟩, ⟨14, true, (21/50)⟩, ⟨45, true, (438561/1000000)⟩, ⟨24, true, (426671/1000000)⟩, ⟨347, true, (132091/1000000)⟩, ⟨567, true, (167279/1000000)⟩, ⟨456, true, (252561/1000000)⟩, ⟨256, true, (289/2000)⟩, ⟨47, true, (21291/125000)⟩, ⟨68, true, (115801/1000000)⟩, ⟨358, true, (53987/250000)⟩, ⟨148, true, (42471/250000)⟩, ⟨267, true, (59041/500000)⟩, ⟨146, true, (117/500)⟩, ⟨149, true, (154603/1000000)⟩, ⟨248, true, (5011/40000)⟩, ⟨368, true, (67669/200000)⟩, ⟨128, true, (355697/500000)⟩, ⟨157, true, (294211/1000000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨24, false, (62904970951/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 36, 37, 41, 47, 57, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [41, 28, 65, 12, 38, 26], ⟨168, false, (353217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [42, 9, 12, 69, 19, 79], ⟨27, true, (164533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [43, 10, 13, 70, 54, 18], ⟨47, false, (71411/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [44, 11, 14, 71, 44], ⟨127, false, (103351/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [45, 12, 15, 72, 34, 36], ⟨278, true, (61973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [46, 13, 16, 73, 46], ⟨147, false, (222017/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [19, 13, 33, 74, 75, 69, 37], ⟨378, true, (137381/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [3, 60, 34, 72, 74, 40], ⟨156, true, (34271/200000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (34271/200000)⟩, ⟨378, true, (137381/1000000)⟩, ⟨147, false, (222017/500000)⟩, ⟨278, true, (61973/500000)⟩, ⟨127, false, (103351/250000)⟩, ⟨47, false, (71411/250000)⟩, ⟨27, true, (164533/1000000)⟩, ⟨168, false, (353217/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [4, 61, 35, 73, 40, 14], ⟨168, true, (211219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 29, 67, 70, 86, 11], ⟨37, true, (17479/125000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,1, false⟩, [15, 10, 3, 68, 72, 2, 65], ⟨157, true, (298359/1000000)⟩⟩, ⟨.polynomial 0, [18, 64], ⟨124, true, (151323/200000)⟩⟩, ⟨.polynomial 46, [65, 12], ⟨128, true, (712603/1000000)⟩⟩, ⟨.polynomial 47, [11, 36, 81], ⟨24, true, (427861/1000000)⟩⟩, ⟨.polynomial 48, [17, 89, 36], ⟨25, true, (348609/1000000)⟩⟩, ⟨.polynomial 50, [5, 38, 34], ⟨34, true, (442251/1000000)⟩⟩]
def state27 : List Endpoint := [⟨34, true, (442251/1000000)⟩, ⟨25, true, (348609/1000000)⟩, ⟨24, true, (427861/1000000)⟩, ⟨128, true, (712603/1000000)⟩, ⟨124, true, (151323/200000)⟩, ⟨157, true, (298359/1000000)⟩, ⟨37, true, (17479/125000)⟩, ⟨168, true, (211219/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [90, 40, 7], ⟨18, true, (21001/50000)⟩⟩, ⟨.polynomial 4, [85, 83, 26], ⟨245, true, (83821/200000)⟩⟩, ⟨.polynomial 75, [86, 45, 25], ⟨246, true, (367847/1000000)⟩⟩, ⟨.polynomial 55, [84, 83, 29], ⟨129, true, (311199/1000000)⟩⟩, ⟨.polynomial 56, [47, 15, 20], ⟨268, true, (354781/1000000)⟩⟩, ⟨.polynomial 76, [40, 80, 29], ⟨134, true, (559803/1000000)⟩⟩, ⟨.polynomial 77, [41, 80, 29], ⟨346, true, (11933/31250)⟩⟩, ⟨.polynomial 57, [82, 16, 29], ⟨138, true, (457903/1000000)⟩⟩]
def state28 : List Endpoint := [⟨138, true, (457903/1000000)⟩, ⟨346, true, (11933/31250)⟩, ⟨134, true, (559803/1000000)⟩, ⟨268, true, (354781/1000000)⟩, ⟨129, true, (311199/1000000)⟩, ⟨246, true, (367847/1000000)⟩, ⟨245, true, (83821/200000)⟩, ⟨18, true, (21001/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [82, 17, 24], ⟨368, true, (171567/500000)⟩⟩, ⟨.polynomial 59, [11, 100, 10, 101, 70], ⟨26, true, (22369/200000)⟩⟩, ⟨.polynomial 7, [10, 101, 103, 102, 71], ⟨36, true, (163669/1000000)⟩⟩, ⟨.polynomial 8, [41, 57, 96, 15, 65], ⟨234, true, (35657/250000)⟩⟩, ⟨.polynomial 9, [96, 15, 58, 39, 69], ⟨278, true, (1551/12500)⟩⟩, ⟨.polynomial 10, [106, 87, 2, 90, 30], ⟨37, true, (69931/500000)⟩⟩, ⟨.polynomial 11, [14, 87, 47, 93, 67], ⟨48, true, (201227/1000000)⟩⟩, ⟨.polynomial 60, [3, 88, 13, 94, 68], ⟨248, true, (128331/1000000)⟩⟩]
def state29 : List Endpoint := [⟨248, true, (128331/1000000)⟩, ⟨48, true, (201227/1000000)⟩, ⟨37, true, (69931/500000)⟩, ⟨278, true, (1551/12500)⟩, ⟨234, true, (35657/250000)⟩, ⟨36, true, (163669/1000000)⟩, ⟨26, true, (22369/200000)⟩, ⟨368, true, (171567/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨248, true, (128331/1000000)⟩, ⟨48, true, (201227/1000000)⟩, ⟨37, true, (69931/500000)⟩, ⟨278, true, (1551/12500)⟩, ⟨36, true, (163669/1000000)⟩, ⟨26, true, (22369/200000)⟩, ⟨368, true, (171567/500000)⟩, ⟨138, true, (457903/1000000)⟩, ⟨346, true, (11933/31250)⟩, ⟨134, true, (559803/1000000)⟩, ⟨268, true, (354781/1000000)⟩, ⟨129, true, (311199/1000000)⟩, ⟨246, true, (367847/1000000)⟩, ⟨245, true, (83821/200000)⟩, ⟨18, true, (21001/50000)⟩, ⟨128, true, (712603/1000000)⟩, ⟨124, true, (151323/200000)⟩, ⟨157, true, (298359/1000000)⟩, ⟨147, false, (222017/500000)⟩, ⟨127, false, (103351/250000)⟩, ⟨47, false, (71411/250000)⟩, ⟨168, false, (353217/1000000)⟩, ⟨678, true, (112753/1000000)⟩, ⟨478, true, (104379/1000000)⟩, ⟨178, true, (113761/500000)⟩, ⟨467, true, (31353/200000)⟩, ⟨147, true, (41839/125000)⟩, ⟨127, true, (152041/500000)⟩, ⟨123, true, (177611/500000)⟩, ⟨57, true, (353279/1000000)⟩, ⟨45, true, (438561/1000000)⟩, ⟨456, true, (252561/1000000)⟩, ⟨47, true, (21291/125000)⟩, ⟨358, true, (53987/250000)⟩, ⟨149, true, (154603/1000000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨138, false, (188034375869/275000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨58, false, (3905470281/5000000000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨25, false, (78559529003/125000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 26, 28, 29, 31, 32, 36, 38, 39, 40, 43, 46, 47, 49, 53, 55, 57, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [13, 34, 16, 56, 41], ⟨145, true, (33519/200000)⟩⟩, ⟨.polynomial 79, [9, 58, 64, 32, 39], ⟨468, true, (18117/125000)⟩⟩, ⟨.polynomial 61, [79, 59, 32, 35, 46], ⟨345, true, (101939/500000)⟩⟩, ⟨.polynomial 62, [19, 57, 14, 2, 43], ⟨149, true, (157439/1000000)⟩⟩, ⟨.polynomial 63, [20, 57, 69, 30, 23], ⟨146, true, (122753/500000)⟩⟩, ⟨.polynomial 64, [70, 29, 20, 58, 24], ⟨168, true, (211491/1000000)⟩⟩, ⟨.polynomial 80, [71, 12, 16, 66, 27], ⟨236, true, (45939/250000)⟩⟩, ⟨.polynomial 83, [39, 34, 80, 75, 25], ⟨27, true, (87539/500000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (87539/500000)⟩, ⟨236, true, (45939/250000)⟩, ⟨168, true, (211491/1000000)⟩, ⟨146, true, (122753/500000)⟩, ⟨149, true, (157439/1000000)⟩, ⟨345, true, (101939/500000)⟩, ⟨468, true, (18117/125000)⟩, ⟨145, true, (33519/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 84, [76, 61, 35, 33, 26], ⟨267, true, (126833/1000000)⟩⟩, ⟨.polynomial 65, [72, 64, 16, 66, 46], ⟨148, true, (172421/1000000)⟩⟩, ⟨.polynomial 67, [7, 80, 67, 12, 73, 39, 30], ⟨358, true, (45387/200000)⟩⟩, ⟨.polynomial 25, [27, 81, 38, 12, 79, 25, 61], ⟨147, true, (66949/200000)⟩⟩, ⟨.polynomial 68, [88, 27, 10, 90, 13, 77, 54], ⟨68, true, (23413/200000)⟩⟩, ⟨.polynomial 69, [36, 91, 83, 29, 14, 40, 52], ⟨47, true, (43851/250000)⟩⟩, ⟨.polynomial 82, [13, 78, 68, 26, 70, 79, 49], ⟨256, true, (74669/500000)⟩⟩, ⟨.polynomial 28, [45, 75, 90, 24, 91, 77, 63], ⟨456, true, (5131/20000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (5131/20000)⟩, ⟨256, true, (74669/500000)⟩, ⟨47, true, (43851/250000)⟩, ⟨68, true, (23413/200000)⟩, ⟨147, true, (66949/200000)⟩, ⟨358, true, (45387/200000)⟩, ⟨148, true, (172421/1000000)⟩, ⟨267, true, (126833/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 72, [44, 39, 23, 84, 85, 4, 55], ⟨347, true, (34393/250000)⟩⟩, ⟨.polynomial 85, [79, 39, 72, 75, 6, 70, 53], ⟨567, true, (16901/100000)⟩⟩, ⟨.polynomial 33, [10, 4, 86], ⟨24, true, (221741/500000)⟩⟩, ⟨.polynomial 34, [24, 94, 4], ⟨25, true, (354183/1000000)⟩⟩, ⟨.polynomial 36, [22, 6, 3], ⟨34, true, (226419/500000)⟩⟩, ⟨.polynomial 37, [97, 96, 5], ⟨45, true, (8851/20000)⟩⟩, ⟨.polynomial 38, [98, 96, 17], ⟨14, true, (215753/500000)⟩⟩, ⟨.polynomial 39, [98, 94, 5], ⟨57, true, (35501/100000)⟩⟩]
def state32 : List Endpoint := [⟨57, true, (35501/100000)⟩, ⟨14, true, (215753/500000)⟩, ⟨45, true, (8851/20000)⟩, ⟨34, true, (226419/500000)⟩, ⟨25, true, (354183/1000000)⟩, ⟨24, true, (221741/500000)⟩, ⟨567, true, (16901/100000)⟩, ⟨347, true, (34393/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 40, [98, 11, 18], ⟨18, true, (105389/250000)⟩⟩, ⟨.polynomial 41, [18, 90, 85], ⟨123, true, (92439/250000)⟩⟩, ⟨.polynomial 73, [68, 91, 21], ⟨246, false, (50261/100000)⟩⟩, ⟨.polynomial 43, [95, 18, 52], ⟨246, true, (188299/500000)⟩⟩, ⟨.polynomial 44, [93, 19, 81], ⟨127, true, (312833/1000000)⟩⟩, ⟨.polynomial 45, [90, 87, 11], ⟨356, true, (35501/100000)⟩⟩, ⟨.polynomial 86, [29], ⟨134, false, (166481/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [83, 16, 106, 36, 103, 42, 85], ⟨169, true, (15661/125000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (15661/125000)⟩, ⟨134, false, (166481/200000)⟩, ⟨356, true, (35501/100000)⟩, ⟨127, true, (312833/1000000)⟩, ⟨246, true, (188299/500000)⟩, ⟨246, false, (50261/100000)⟩, ⟨123, true, (92439/250000)⟩, ⟨18, true, (105389/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨169, true, (15661/125000)⟩, ⟨134, false, (166481/200000)⟩, ⟨356, true, (35501/100000)⟩, ⟨127, true, (312833/1000000)⟩, ⟨246, true, (188299/500000)⟩, ⟨246, false, (50261/100000)⟩, ⟨123, true, (92439/250000)⟩, ⟨18, true, (105389/250000)⟩, ⟨57, true, (35501/100000)⟩, ⟨14, true, (215753/500000)⟩, ⟨45, true, (8851/20000)⟩, ⟨34, true, (226419/500000)⟩, ⟨25, true, (354183/1000000)⟩, ⟨24, true, (221741/500000)⟩, ⟨567, true, (16901/100000)⟩, ⟨347, true, (34393/250000)⟩, ⟨456, true, (5131/20000)⟩, ⟨256, true, (74669/500000)⟩, ⟨47, true, (43851/250000)⟩, ⟨68, true, (23413/200000)⟩, ⟨148, true, (172421/1000000)⟩, ⟨267, true, (126833/1000000)⟩, ⟨27, true, (87539/500000)⟩, ⟨146, true, (122753/500000)⟩, ⟨149, true, (157439/1000000)⟩, ⟨345, true, (101939/500000)⟩, ⟨468, true, (18117/125000)⟩, ⟨248, true, (128331/1000000)⟩, ⟨48, true, (201227/1000000)⟩, ⟨37, true, (69931/500000)⟩, ⟨278, true, (1551/12500)⟩, ⟨36, true, (163669/1000000)⟩, ⟨368, true, (171567/500000)⟩, ⟨245, true, (83821/200000)⟩, ⟨128, true, (712603/1000000)⟩, ⟨124, true, (151323/200000)⟩, ⟨157, true, (298359/1000000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 45, 47, 48, 49, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [50, 30, 69, 22, 10, 33, 56], ⟨457, true, (237597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [51, 31, 70, 23, 10, 36, 21], ⟨147, true, (342087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [52, 32, 71, 24, 76, 6, 28], ⟨467, true, (81293/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [53, 33, 72, 25, 10, 37], ⟨178, true, (29081/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [53, 6, 77, 35, 51, 42], ⟨368, false, (232813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [54, 65, 13, 34, 33, 67, 61], ⟨478, true, (20997/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [52, 22, 79, 80, 19, 18], ⟨26, true, (57449/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [53, 23, 80, 81, 18, 82], ⟨36, true, (82597/500000)⟩⟩]
def state34 : List Endpoint := [⟨36, true, (82597/500000)⟩, ⟨26, true, (57449/500000)⟩, ⟨478, true, (20997/200000)⟩, ⟨368, false, (232813/500000)⟩, ⟨178, true, (29081/125000)⟩, ⟨467, true, (81293/500000)⟩, ⟨147, true, (342087/1000000)⟩, ⟨457, true, (237597/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [54, 24, 81, 82, 57, 33], ⟨356, false, (568473/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [54, 32, 81, 83, 78, 3, 5], ⟨678, true, (113529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [53, 33, 74, 14, 50, 30], ⟨168, false, (21041/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [54, 9, 14, 78, 24, 87], ⟨27, true, (7009/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 10, 15, 79, 55], ⟨127, false, (406029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [56, 11, 16, 80, 40, 47], ⟨278, true, (3163/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [57, 12, 17, 81, 57], ⟨147, false, (435283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [20, 12, 36, 82, 83, 77, 47], ⟨378, true, (139283/1000000)⟩⟩]
def state35 : List Endpoint := [⟨378, true, (139283/1000000)⟩, ⟨147, false, (435283/1000000)⟩, ⟨278, true, (3163/25000)⟩, ⟨127, false, (406029/1000000)⟩, ⟨27, true, (7009/40000)⟩, ⟨168, false, (21041/62500)⟩, ⟨678, true, (113529/1000000)⟩, ⟨356, false, (568473/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [3, 68, 37, 80, 51, 14], ⟨146, true, (50331/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [4, 69, 38, 81, 83, 53], ⟨156, true, (87709/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [5, 70, 39, 82, 52, 14], ⟨168, true, (216507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [10, 33, 76, 79, 94, 11], ⟨37, true, (1757/12500)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,1, false⟩, [15, 10, 4, 77, 81, 2, 74], ⟨157, true, (301461/1000000)⟩⟩, ⟨.polynomial 0, [18, 73], ⟨124, true, (190609/250000)⟩⟩, ⟨.polynomial 46, [74, 12], ⟨128, true, (713379/1000000)⟩⟩, ⟨.polynomial 47, [11, 41, 90], ⟨24, true, (443629/1000000)⟩⟩]
def state36 : List Endpoint := [⟨24, true, (443629/1000000)⟩, ⟨128, true, (713379/1000000)⟩, ⟨124, true, (190609/250000)⟩, ⟨157, true, (301461/1000000)⟩, ⟨37, true, (1757/12500)⟩, ⟨168, true, (216507/1000000)⟩, ⟨156, true, (87709/500000)⟩, ⟨146, true, (50331/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [17, 97, 41], ⟨25, true, (89309/250000)⟩⟩, ⟨.polynomial 50, [5, 43, 40], ⟨34, true, (14173/31250)⟩⟩, ⟨.polynomial 53, [98, 45, 7], ⟨18, true, (106643/250000)⟩⟩, ⟨.polynomial 4, [94, 92, 26], ⟨245, true, (423597/1000000)⟩⟩, ⟨.polynomial 87, [71, 92, 11], ⟨246, false, (496461/1000000)⟩⟩, ⟨.polynomial 75, [96, 50, 26], ⟨246, true, (382419/1000000)⟩⟩, ⟨.polynomial 55, [94, 93, 30], ⟨129, true, (38911/125000)⟩⟩, ⟨.polynomial 56, [52, 17, 21], ⟨268, true, (183441/500000)⟩⟩]
def state37 : List Endpoint := [⟨268, true, (183441/500000)⟩, ⟨129, true, (38911/125000)⟩, ⟨246, true, (382419/1000000)⟩, ⟨246, false, (496461/1000000)⟩, ⟨245, true, (423597/1000000)⟩, ⟨18, true, (106643/250000)⟩, ⟨34, true, (14173/31250)⟩, ⟨25, true, (89309/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨268, true, (183441/500000)⟩, ⟨129, true, (38911/125000)⟩, ⟨246, true, (382419/1000000)⟩, ⟨246, false, (496461/1000000)⟩, ⟨245, true, (423597/1000000)⟩, ⟨18, true, (106643/250000)⟩, ⟨34, true, (14173/31250)⟩, ⟨25, true, (89309/250000)⟩, ⟨24, true, (443629/1000000)⟩, ⟨128, true, (713379/1000000)⟩, ⟨124, true, (190609/250000)⟩, ⟨157, true, (301461/1000000)⟩, ⟨378, true, (139283/1000000)⟩, ⟨147, false, (435283/1000000)⟩, ⟨127, false, (406029/1000000)⟩, ⟨168, false, (21041/62500)⟩, ⟨678, true, (113529/1000000)⟩, ⟨478, true, (20997/200000)⟩, ⟨178, true, (29081/125000)⟩, ⟨467, true, (81293/500000)⟩, ⟨147, true, (342087/1000000)⟩, ⟨457, true, (237597/1000000)⟩, ⟨134, false, (166481/200000)⟩, ⟨127, true, (312833/1000000)⟩, ⟨123, true, (92439/250000)⟩, ⟨45, true, (8851/20000)⟩, ⟨347, true, (34393/250000)⟩, ⟨456, true, (5131/20000)⟩, ⟨47, true, (43851/250000)⟩, ⟨149, true, (157439/1000000)⟩, ⟨248, true, (128331/1000000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨125, false, (778207064247/1000000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 19, 21, 22, 26, 28, 29, 30, 31, 33, 35, 38, 42, 47, 48, 50, 56, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [26, 52, 20], ⟨134, true, (572659/1000000)⟩⟩, ⟨.polynomial 77, [27, 52, 20], ⟨346, true, (196579/500000)⟩⟩, ⟨.polynomial 57, [54, 14, 20], ⟨138, true, (464931/1000000)⟩⟩, ⟨.polynomial 58, [54, 15, 19], ⟨368, true, (86453/250000)⟩⟩, ⟨.polynomial 59, [12, 71, 11, 72, 44], ⟨26, true, (115359/1000000)⟩⟩, ⟨.polynomial 7, [11, 72, 74, 73, 45], ⟨36, true, (33059/200000)⟩⟩, ⟨.polynomial 8, [30, 36, 68, 16, 40], ⟨234, true, (36741/250000)⟩⟩, ⟨.polynomial 9, [68, 16, 37, 30, 44], ⟨278, true, (63303/500000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (63303/500000)⟩, ⟨234, true, (36741/250000)⟩, ⟨36, true, (33059/200000)⟩, ⟨26, true, (115359/1000000)⟩, ⟨368, true, (86453/250000)⟩, ⟨138, true, (464931/1000000)⟩, ⟨346, true, (196579/500000)⟩, ⟨134, true, (572659/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [14, 58, 33, 64, 41], ⟨48, true, (51179/250000)⟩⟩, ⟨.polynomial 60, [2, 59, 13, 65, 42], ⟨248, true, (32587/250000)⟩⟩, ⟨.polynomial 78, [14, 39, 20, 59, 46], ⟨145, true, (170617/1000000)⟩⟩, ⟨.polynomial 79, [9, 61, 67, 38, 44], ⟨468, true, (148429/1000000)⟩⟩, ⟨.polynomial 62, [22, 59, 13, 1, 47], ⟨149, true, (159363/1000000)⟩⟩, ⟨.polynomial 63, [23, 59, 71, 33, 27], ⟨146, true, (63247/250000)⟩⟩, ⟨.polynomial 64, [72, 32, 23, 60, 28], ⟨168, true, (43337/200000)⟩⟩, ⟨.polynomial 80, [73, 11, 15, 68, 30], ⟨236, true, (196879/1000000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (196879/1000000)⟩, ⟨168, true, (43337/200000)⟩, ⟨146, true, (63247/250000)⟩, ⟨149, true, (159363/1000000)⟩, ⟨468, true, (148429/1000000)⟩, ⟨145, true, (170617/1000000)⟩, ⟨248, true, (32587/250000)⟩, ⟨48, true, (51179/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 83, [44, 39, 81, 77, 29], ⟨27, true, (18567/100000)⟩⟩, ⟨.polynomial 84, [78, 63, 40, 36, 30], ⟨267, true, (68359/500000)⟩⟩, ⟨.polynomial 65, [74, 66, 15, 68, 50], ⟨148, true, (174027/1000000)⟩⟩, ⟨.polynomial 25, [29, 82, 42, 10, 80, 24, 63], ⟨147, true, (342599/1000000)⟩⟩, ⟨.polynomial 88, [14, 81, 71, 28, 84, 13, 23], ⟨37, true, (141597/1000000)⟩⟩, ⟨.polynomial 89, [67, 11, 37, 31, 6, 82, 24], ⟨178, true, (239359/1000000)⟩⟩, ⟨.polynomial 68, [90, 31, 10, 92, 13, 80, 59], ⟨68, true, (58961/500000)⟩⟩, ⟨.polynomial 69, [40, 93, 86, 33, 14, 46, 57], ⟨47, true, (22461/125000)⟩⟩]
def state40 : List Endpoint := [⟨47, true, (22461/125000)⟩, ⟨68, true, (58961/500000)⟩, ⟨178, true, (239359/1000000)⟩, ⟨37, true, (141597/1000000)⟩, ⟨147, true, (342599/1000000)⟩, ⟨148, true, (174027/1000000)⟩, ⟨267, true, (68359/500000)⟩, ⟨27, true, (18567/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 82, [13, 81, 71, 26, 73, 82, 55], ⟨256, true, (153519/1000000)⟩⟩, ⟨.polynomial 28, [50, 78, 92, 24, 93, 80, 67], ⟨456, true, (129633/500000)⟩⟩, ⟨.polynomial 90, [0, 78, 45, 81, 47, 79, 48], ⟨567, true, (171321/1000000)⟩⟩, ⟨.polynomial 72, [51, 44, 24, 88, 89, 7, 61], ⟨347, true, (141453/1000000)⟩⟩, ⟨.polynomial 33, [11, 4, 89], ⟨24, true, (229179/500000)⟩⟩, ⟨.polynomial 34, [24, 96, 4], ⟨25, true, (180939/500000)⟩⟩, ⟨.polynomial 36, [9, 6, 2], ⟨34, true, (231369/500000)⟩⟩, ⟨.polynomial 37, [99, 98, 5], ⟨45, true, (222633/500000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (222633/500000)⟩, ⟨34, true, (231369/500000)⟩, ⟨25, true, (180939/500000)⟩, ⟨24, true, (229179/500000)⟩, ⟨347, true, (141453/1000000)⟩, ⟨567, true, (171321/1000000)⟩, ⟨456, true, (129633/500000)⟩, ⟨256, true, (153519/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨45, true, (222633/500000)⟩, ⟨34, true, (231369/500000)⟩, ⟨25, true, (180939/500000)⟩, ⟨24, true, (229179/500000)⟩, ⟨347, true, (141453/1000000)⟩, ⟨567, true, (171321/1000000)⟩, ⟨456, true, (129633/500000)⟩, ⟨256, true, (153519/1000000)⟩, ⟨47, true, (22461/125000)⟩, ⟨68, true, (58961/500000)⟩, ⟨178, true, (239359/1000000)⟩, ⟨37, true, (141597/1000000)⟩, ⟨148, true, (174027/1000000)⟩, ⟨267, true, (68359/500000)⟩, ⟨27, true, (18567/100000)⟩, ⟨236, true, (196879/1000000)⟩, ⟨146, true, (63247/250000)⟩, ⟨149, true, (159363/1000000)⟩, ⟨468, true, (148429/1000000)⟩, ⟨145, true, (170617/1000000)⟩, ⟨248, true, (32587/250000)⟩, ⟨48, true, (51179/250000)⟩, ⟨278, true, (63303/500000)⟩, ⟨36, true, (33059/200000)⟩, ⟨368, true, (86453/250000)⟩, ⟨245, true, (423597/1000000)⟩, ⟨128, true, (713379/1000000)⟩, ⟨124, true, (190609/250000)⟩, ⟨157, true, (301461/1000000)⟩, ⟨467, true, (81293/500000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 36, 41, 42, 43, 51, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 38, [66, 64, 16], ⟨14, true, (109747/250000)⟩⟩, ⟨.polynomial 39, [66, 63, 6], ⟨57, true, (357321/1000000)⟩⟩, ⟨.polynomial 41, [17, 58, 53], ⟨123, true, (382879/1000000)⟩⟩, ⟨.polynomial 73, [38, 59, 19], ⟨246, false, (61891/125000)⟩⟩, ⟨.polynomial 43, [63, 17, 33], ⟨246, true, (24519/62500)⟩⟩, ⟨.polynomial 44, [61, 18, 49], ⟨127, true, (161359/500000)⟩⟩, ⟨.polynomial 45, [58, 55, 11], ⟨356, true, (357321/1000000)⟩⟩, ⟨.polynomial 86, [26], ⟨134, false, (829383/1000000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (829383/1000000)⟩, ⟨356, true, (357321/1000000)⟩, ⟨127, true, (161359/500000)⟩, ⟨246, true, (24519/62500)⟩, ⟨246, false, (61891/125000)⟩, ⟨123, true, (382879/1000000)⟩, ⟨57, true, (357321/1000000)⟩, ⟨14, true, (109747/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [50, 30, 69, 22, 8, 33, 56], ⟨457, true, (30103/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [51, 31, 70, 23, 8, 36, 21], ⟨147, true, (173603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [52, 32, 71, 24, 76, 5, 28], ⟨467, true, (167803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [52, 4, 76, 34, 50, 42], ⟨368, false, (465337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 64, 10, 23, 33, 66, 60], ⟨478, true, (26343/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [51, 19, 78, 79, 16, 15], ⟨26, true, (118149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [52, 20, 79, 80, 15, 81], ⟨36, true, (8331/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [52, 31, 79, 81, 76, 2, 25], ⟨678, true, (11449/100000)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (11449/100000)⟩, ⟨36, true, (8331/50000)⟩, ⟨26, true, (118149/1000000)⟩, ⟨478, true, (26343/250000)⟩, ⟨368, false, (465337/1000000)⟩, ⟨467, true, (167803/1000000)⟩, ⟨147, true, (173603/500000)⟩, ⟨457, true, (30103/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [51, 32, 72, 11, 51], ⟨146, false, (88953/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [52, 33, 73, 12, 50, 29], ⟨168, false, (2009/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [53, 8, 12, 77, 21, 86], ⟨27, true, (5817/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [54, 9, 13, 78, 54], ⟨247, false, (21399/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 10, 14, 79, 55], ⟨127, false, (40091/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [56, 11, 15, 80, 41, 47], ⟨278, true, (16111/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [57, 12, 16, 81, 57], ⟨147, false, (212699/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [19, 12, 36, 82, 83, 77, 47], ⟨378, true, (28097/200000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (28097/200000)⟩, ⟨147, false, (212699/500000)⟩, ⟨278, true, (16111/125000)⟩, ⟨127, false, (40091/100000)⟩, ⟨247, false, (21399/125000)⟩, ⟨27, true, (5817/31250)⟩, ⟨168, false, (2009/6250)⟩, ⟨146, false, (88953/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 68, 37, 80, 59, 4], ⟨246, false, (490597/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, false⟩, [4, 69, 38, 81, 84, 2], ⟨467, false, (3226/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 70, 39, 82, 84, 54], ⟨156, true, (178377/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [6, 71, 40, 83, 53, 37], ⟨168, true, (13813/62500)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,1, false⟩, [16, 12, 4, 77, 81, 1, 74], ⟨157, true, (304041/1000000)⟩⟩, ⟨.polynomial 0, [18, 73], ⟨124, true, (767653/1000000)⟩⟩, ⟨.polynomial 46, [74, 14], ⟨128, true, (35717/50000)⟩⟩, ⟨.polynomial 47, [12, 39, 90], ⟨24, true, (28677/62500)⟩⟩]
def state45 : List Endpoint := [⟨24, true, (28677/62500)⟩, ⟨128, true, (35717/50000)⟩, ⟨124, true, (767653/1000000)⟩, ⟨157, true, (304041/1000000)⟩, ⟨168, true, (13813/62500)⟩, ⟨156, true, (178377/1000000)⟩, ⟨467, false, (3226/15625)⟩, ⟨246, false, (490597/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [18, 97, 39], ⟨25, true, (91167/250000)⟩⟩, ⟨.polynomial 53, [97, 42, 5], ⟨18, true, (43193/100000)⟩⟩, ⟨.polynomial 4, [93, 91, 25], ⟨245, true, (53353/125000)⟩⟩, ⟨.polynomial 75, [94, 48, 24], ⟨246, true, (397521/1000000)⟩⟩, ⟨.polynomial 56, [49, 14, 20], ⟨268, true, (5939/15625)⟩⟩, ⟨.polynomial 76, [41, 87, 27], ⟨134, true, (581659/1000000)⟩⟩, ⟨.polynomial 77, [42, 87, 27], ⟨346, true, (25141/62500)⟩⟩, ⟨.polynomial 57, [89, 15, 49], ⟨138, true, (118211/250000)⟩⟩]
def state46 : List Endpoint := [⟨138, true, (118211/250000)⟩, ⟨346, true, (25141/62500)⟩, ⟨134, true, (581659/1000000)⟩, ⟨268, true, (5939/15625)⟩, ⟨246, true, (397521/1000000)⟩, ⟨245, true, (53353/125000)⟩, ⟨18, true, (43193/100000)⟩, ⟨25, true, (91167/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨138, true, (118211/250000)⟩, ⟨346, true, (25141/62500)⟩, ⟨134, true, (581659/1000000)⟩, ⟨268, true, (5939/15625)⟩, ⟨246, true, (397521/1000000)⟩, ⟨245, true, (53353/125000)⟩, ⟨18, true, (43193/100000)⟩, ⟨25, true, (91167/250000)⟩, ⟨24, true, (28677/62500)⟩, ⟨128, true, (35717/50000)⟩, ⟨124, true, (767653/1000000)⟩, ⟨157, true, (304041/1000000)⟩, ⟨467, false, (3226/15625)⟩, ⟨246, false, (490597/1000000)⟩, ⟨378, true, (28097/200000)⟩, ⟨147, false, (212699/500000)⟩, ⟨127, false, (40091/100000)⟩, ⟨168, false, (2009/6250)⟩, ⟨146, false, (88953/250000)⟩, ⟨678, true, (11449/100000)⟩, ⟨36, true, (8331/50000)⟩, ⟨478, true, (26343/250000)⟩, ⟨467, true, (167803/1000000)⟩, ⟨147, true, (173603/500000)⟩, ⟨457, true, (30103/125000)⟩, ⟨134, false, (829383/1000000)⟩, ⟨127, true, (161359/500000)⟩, ⟨123, true, (382879/1000000)⟩, ⟨45, true, (222633/500000)⟩, ⟨34, true, (231369/500000)⟩, ⟨456, true, (129633/500000)⟩, ⟨47, true, (22461/125000)⟩, ⟨178, true, (239359/1000000)⟩, ⟨149, true, (159363/1000000)⟩, ⟨248, true, (32587/250000)⟩, ⟨149, false, (391360322217/1000000000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨249, false, (403233232689/500000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 22, 23, 24, 25, 27, 29, 30, 31, 32, 34, 37, 40, 41, 46, 48, 50, 57, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [54, 14, 19], ⟨368, true, (13919/40000)⟩⟩, ⟨.polynomial 59, [9, 71, 8, 72, 44], ⟨26, true, (118619/1000000)⟩⟩, ⟨.polynomial 8, [29, 36, 67, 12, 40], ⟨234, true, (150617/1000000)⟩⟩, ⟨.polynomial 11, [32, 56, 31, 62, 40], ⟨48, true, (207439/1000000)⟩⟩, ⟨.polynomial 60, [1, 57, 9, 63, 41], ⟨248, true, (1649/12500)⟩⟩, ⟨.polynomial 78, [10, 38, 15, 57, 44], ⟨145, true, (172867/1000000)⟩⟩, ⟨.polynomial 79, [7, 59, 65, 36, 43], ⟨468, true, (18891/125000)⟩⟩, ⟨.polynomial 63, [17, 56, 68, 30, 23], ⟨146, true, (32327/125000)⟩⟩]
def state47 : List Endpoint := [⟨146, true, (32327/125000)⟩, ⟨468, true, (18891/125000)⟩, ⟨145, true, (172867/1000000)⟩, ⟨248, true, (1649/12500)⟩, ⟨48, true, (207439/1000000)⟩, ⟨234, true, (150617/1000000)⟩, ⟨26, true, (118619/1000000)⟩, ⟨368, true, (13919/40000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [69, 40, 17, 57, 24], ⟨168, true, (221231/1000000)⟩⟩, ⟨.polynomial 91, [80, 28, 76, 2, 21], ⟨68, true, (23929/200000)⟩⟩, ⟨.polynomial 80, [71, 9, 13, 66, 27], ⟨236, true, (210647/1000000)⟩⟩, ⟨.polynomial 92, [15, 60, 72, 33, 29], ⟨267, true, (1847/12500)⟩⟩, ⟨.polynomial 83, [43, 38, 80, 76, 27], ⟨27, true, (19731/100000)⟩⟩, ⟨.polynomial 93, [77, 45, 39, 34, 28], ⟨278, true, (66133/500000)⟩⟩, ⟨.polynomial 65, [73, 65, 14, 67, 50], ⟨148, true, (35167/200000)⟩⟩, ⟨.polynomial 25, [25, 81, 41, 11, 79, 21, 62], ⟨147, true, (350223/1000000)⟩⟩]
def state48 : List Endpoint := [⟨147, true, (350223/1000000)⟩, ⟨148, true, (35167/200000)⟩, ⟨278, true, (66133/500000)⟩, ⟨27, true, (19731/100000)⟩, ⟨267, true, (1847/12500)⟩, ⟨236, true, (210647/1000000)⟩, ⟨68, true, (23929/200000)⟩, ⟨168, true, (221231/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 88, [36, 80, 70, 24, 83, 13, 29], ⟨37, true, (29423/200000)⟩⟩, ⟨.polynomial 89, [66, 12, 36, 27, 8, 81, 30], ⟨178, true, (246091/1000000)⟩⟩, ⟨.polynomial 69, [39, 90, 84, 28, 14, 44, 56], ⟨47, true, (183939/1000000)⟩⟩, ⟨.polynomial 82, [13, 79, 69, 23, 71, 80, 54], ⟨256, true, (78821/500000)⟩⟩, ⟨.polynomial 28, [48, 76, 90, 22, 91, 78, 65], ⟨456, true, (130577/500000)⟩⟩, ⟨.polynomial 90, [0, 76, 43, 79, 45, 77, 46], ⟨567, true, (22031/125000)⟩⟩, ⟨.polynomial 72, [49, 43, 22, 86, 87, 6, 60], ⟨347, true, (72571/500000)⟩⟩, ⟨.polynomial 33, [10, 4, 87], ⟨24, true, (474249/1000000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (474249/1000000)⟩, ⟨347, true, (72571/500000)⟩, ⟨567, true, (22031/125000)⟩, ⟨456, true, (130577/500000)⟩, ⟨256, true, (78821/500000)⟩, ⟨47, true, (183939/1000000)⟩, ⟨178, true, (246091/1000000)⟩, ⟨37, true, (29423/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨24, true, (474249/1000000)⟩, ⟨347, true, (72571/500000)⟩, ⟨567, true, (22031/125000)⟩, ⟨456, true, (130577/500000)⟩, ⟨256, true, (78821/500000)⟩, ⟨47, true, (183939/1000000)⟩, ⟨178, true, (246091/1000000)⟩, ⟨37, true, (29423/200000)⟩, ⟨148, true, (35167/200000)⟩, ⟨278, true, (66133/500000)⟩, ⟨27, true, (19731/100000)⟩, ⟨267, true, (1847/12500)⟩, ⟨236, true, (210647/1000000)⟩, ⟨68, true, (23929/200000)⟩, ⟨146, true, (32327/125000)⟩, ⟨468, true, (18891/125000)⟩, ⟨248, true, (1649/12500)⟩, ⟨48, true, (207439/1000000)⟩, ⟨26, true, (118619/1000000)⟩, ⟨368, true, (13919/40000)⟩, ⟨245, true, (53353/125000)⟩, ⟨128, true, (35717/50000)⟩, ⟨124, true, (767653/1000000)⟩, ⟨157, true, (304041/1000000)⟩, ⟨36, true, (8331/50000)⟩, ⟨467, true, (167803/1000000)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨18, false, (68691/100000)⟩, ⟨14, false, (68691/100000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨38, false, (47808925397/85937500000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨12, false, (6206987451/20000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (116874988891/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 29, 33, 34, 35, 44, 46, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 34, [18, 56, 4], ⟨25, true, (369261/1000000)⟩⟩, ⟨.polynomial 35, [11, 37, 53], ⟨278, false, (10969/50000)⟩⟩, ⟨.polynomial 36, [9, 7, 3], ⟨34, true, (119049/250000)⟩⟩, ⟨.polynomial 37, [60, 59, 6], ⟨45, true, (223577/500000)⟩⟩, ⟨.polynomial 38, [61, 59, 18], ⟨14, true, (55577/125000)⟩⟩, ⟨.polynomial 39, [61, 58, 7], ⟨57, true, (45281/125000)⟩⟩, ⟨.polynomial 41, [18, 53, 49], ⟨123, true, (396647/1000000)⟩⟩, ⟨.polynomial 73, [36, 54, 21], ⟨246, false, (979/2000)⟩⟩]
def state50 : List Endpoint := [⟨246, false, (979/2000)⟩, ⟨123, true, (396647/1000000)⟩, ⟨57, true, (45281/125000)⟩, ⟨14, true, (55577/125000)⟩, ⟨45, true, (223577/500000)⟩, ⟨34, true, (119049/250000)⟩, ⟨278, false, (10969/50000)⟩, ⟨25, true, (369261/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 43, [58, 19, 33], ⟨246, true, (408563/1000000)⟩⟩, ⟨.polynomial 44, [56, 20, 47], ⟨127, true, (1043/3125)⟩⟩, ⟨.polynomial 45, [54, 51, 12], ⟨356, true, (45281/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [47, 20, 63, 21, 48, 41], ⟨17, false, (439947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [48, 21, 64, 22, 8, 32, 52], ⟨457, true, (122907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [49, 22, 65, 23, 8, 35, 21], ⟨147, true, (353569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [50, 23, 66, 24, 71, 5, 29], ⟨467, true, (173081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [50, 4, 71, 39, 48, 41], ⟨368, false, (465101/1000000)⟩⟩]
def state51 : List Endpoint := [⟨368, false, (465101/1000000)⟩, ⟨467, true, (173081/1000000)⟩, ⟨147, true, (353569/1000000)⟩, ⟨457, true, (122907/500000)⟩, ⟨17, false, (439947/1000000)⟩, ⟨356, true, (45281/125000)⟩, ⟨127, true, (1043/3125)⟩, ⟨246, true, (408563/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 60, 10, 23, 33, 62, 56], ⟨478, true, (105673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [49, 20, 73, 74, 17, 16], ⟨26, true, (60751/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [49, 32, 73, 75, 70, 1, 24], ⟨678, true, (57721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [48, 33, 66, 10, 48], ⟨146, false, (339553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [49, 34, 67, 11, 48, 28], ⟨168, false, (38209/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [50, 7, 11, 71, 21, 79], ⟨27, true, (198467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [51, 8, 12, 72, 51], ⟨247, false, (153787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [52, 9, 13, 73, 52], ⟨127, false, (394547/1000000)⟩⟩]
def state52 : List Endpoint := [⟨127, false, (394547/1000000)⟩, ⟨247, false, (153787/1000000)⟩, ⟨27, true, (198467/1000000)⟩, ⟨168, false, (38209/125000)⟩, ⟨146, false, (339553/1000000)⟩, ⟨678, true, (57721/500000)⟩, ⟨26, true, (60751/500000)⟩, ⟨478, true, (105673/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [53, 10, 14, 74, 53], ⟨147, false, (103589/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [54, 11, 15, 75, 53, 33], ⟨178, false, (81741/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [18, 11, 37, 76, 77, 72, 45], ⟨378, true, (70721/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 65, 38, 74, 56, 4], ⟨246, false, (480841/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,7, true⟩, [4, 66, 39, 75, 4], ⟨267, false, (208547/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, true⟩, [5, 67, 40, 76, 57, 27], ⟨268, false, (477397/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, false⟩, [6, 68, 41, 77, 80, 5], ⟨467, false, (197097/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [7, 69, 42, 78, 80, 54], ⟨156, true, (90931/500000)⟩⟩]
def state53 : List Endpoint := [⟨156, true, (90931/500000)⟩, ⟨467, false, (197097/1000000)⟩, ⟨268, false, (477397/1000000)⟩, ⟨267, false, (208547/1000000)⟩, ⟨246, false, (480841/1000000)⟩, ⟨378, true, (70721/500000)⟩, ⟨178, false, (81741/250000)⟩, ⟨147, false, (103589/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [8, 70, 43, 79, 53, 38], ⟨168, true, (113193/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,1, false⟩, [17, 14, 6, 74, 78, 1, 72], ⟨157, true, (306877/1000000)⟩⟩, ⟨.polynomial 47, [12, 39, 84], ⟨24, true, (237703/500000)⟩⟩, ⟨.polynomial 48, [17, 91, 39], ⟨25, true, (23259/62500)⟩⟩, ⟨.polynomial 53, [91, 49, 3], ⟨18, true, (439031/1000000)⟩⟩, ⟨.polynomial 4, [87, 85, 24], ⟨245, true, (215907/500000)⟩⟩, ⟨.polynomial 5, [88, 28, 24], ⟨124, true, (780329/1000000)⟩⟩, ⟨.polynomial 75, [89, 50, 24], ⟨246, true, (413841/1000000)⟩⟩]
def state54 : List Endpoint := [⟨246, true, (413841/1000000)⟩, ⟨124, true, (780329/1000000)⟩, ⟨245, true, (215907/500000)⟩, ⟨18, true, (439031/1000000)⟩, ⟨25, true, (23259/62500)⟩, ⟨24, true, (237703/500000)⟩, ⟨157, true, (306877/1000000)⟩, ⟨168, true, (113193/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨246, true, (413841/1000000)⟩, ⟨124, true, (780329/1000000)⟩, ⟨245, true, (215907/500000)⟩, ⟨18, true, (439031/1000000)⟩, ⟨25, true, (23259/62500)⟩, ⟨24, true, (237703/500000)⟩, ⟨157, true, (306877/1000000)⟩, ⟨467, false, (197097/1000000)⟩, ⟨268, false, (477397/1000000)⟩, ⟨267, false, (208547/1000000)⟩, ⟨246, false, (480841/1000000)⟩, ⟨378, true, (70721/500000)⟩, ⟨178, false, (81741/250000)⟩, ⟨147, false, (103589/250000)⟩, ⟨127, false, (394547/1000000)⟩, ⟨168, false, (38209/125000)⟩, ⟨146, false, (339553/1000000)⟩, ⟨678, true, (57721/500000)⟩, ⟨478, true, (105673/1000000)⟩, ⟨467, true, (173081/1000000)⟩, ⟨147, true, (353569/1000000)⟩, ⟨457, true, (122907/500000)⟩, ⟨17, false, (439947/1000000)⟩, ⟨127, true, (1043/3125)⟩, ⟨123, true, (396647/1000000)⟩, ⟨45, true, (223577/500000)⟩, ⟨34, true, (119049/250000)⟩, ⟨347, true, (72571/500000)⟩, ⟨456, true, (130577/500000)⟩, ⟨47, true, (183939/1000000)⟩, ⟨178, true, (246091/1000000)⟩, ⟨278, true, (66133/500000)⟩, ⟨267, true, (1847/12500)⟩, ⟨248, true, (1649/12500)⟩, ⟨358, false, (10177/25000)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨45, false, (16140948117/25000000000)⟩, ⟨13, false, (28842183153/50000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (1632523490871/5500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14823/25000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 25, 26, 27, 28, 30, 33, 36, 37, 41, 43, 45, 46, 49, 51, 56, 66, 67, 68, 69, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 96, 97] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 56, [32, 31, 17], ⟨268, true, (98867/250000)⟩⟩, ⟨.polynomial 76, [28, 47, 21], ⟨134, true, (591711/1000000)⟩⟩, ⟨.polynomial 77, [29, 47, 21], ⟨346, true, (411223/1000000)⟩⟩, ⟨.polynomial 57, [49, 14, 33], ⟨138, true, (480533/1000000)⟩⟩, ⟨.polynomial 58, [49, 15, 21], ⟨368, true, (87471/250000)⟩⟩, ⟨.polynomial 59, [10, 62, 9, 63, 43], ⟨26, true, (30521/250000)⟩⟩, ⟨.polynomial 8, [30, 39, 59, 7, 42], ⟨234, true, (155083/1000000)⟩⟩, ⟨.polynomial 11, [33, 51, 32, 57, 42], ⟨48, true, (42189/200000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (42189/200000)⟩, ⟨234, true, (155083/1000000)⟩, ⟨26, true, (30521/250000)⟩, ⟨368, true, (87471/250000)⟩, ⟨138, true, (480533/1000000)⟩, ⟨346, true, (411223/1000000)⟩, ⟨134, true, (591711/1000000)⟩, ⟨268, true, (98867/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 60, [1, 52, 10, 58, 43], ⟨248, true, (419/3125)⟩⟩, ⟨.polynomial 79, [6, 53, 59, 37, 44], ⟨468, true, (19201/125000)⟩⟩, ⟨.polynomial 63, [11, 52, 61, 30, 24], ⟨146, true, (133637/500000)⟩⟩, ⟨.polynomial 94, [5, 53, 66, 62, 20], ⟨16, true, (19183/200000)⟩⟩, ⟨.polynomial 80, [63, 7, 11, 59, 27], ⟨236, true, (226771/1000000)⟩⟩, ⟨.polynomial 92, [13, 55, 64, 32, 29], ⟨267, true, (160751/1000000)⟩⟩, ⟨.polynomial 95, [3, 31, 4, 56, 21], ⟨168, true, (9161/40000)⟩⟩, ⟨.polynomial 83, [44, 38, 71, 67, 28], ⟨27, true, (210781/1000000)⟩⟩]
def state56 : List Endpoint := [⟨27, true, (210781/1000000)⟩, ⟨168, true, (9161/40000)⟩, ⟨267, true, (160751/1000000)⟩, ⟨236, true, (226771/1000000)⟩, ⟨16, true, (19183/200000)⟩, ⟨146, true, (133637/500000)⟩, ⟨468, true, (19201/125000)⟩, ⟨248, true, (419/3125)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 96, [45, 61, 71, 43, 23], ⟨37, true, (38819/250000)⟩⟩, ⟨.polynomial 97, [73, 35, 71, 37, 29], ⟨47, true, (95369/500000)⟩⟩, ⟨.polynomial 98, [70, 35, 4, 36, 25], ⟨278, true, (140657/1000000)⟩⟩, ⟨.polynomial 99, [40, 61, 38, 25, 32], ⟨567, true, (183357/1000000)⟩⟩, ⟨.polynomial 65, [70, 63, 16, 64, 54], ⟨148, true, (177591/1000000)⟩⟩, ⟨.polynomial 25, [22, 75, 44, 13, 73, 24, 62], ⟨147, true, (180311/500000)⟩⟩, ⟨.polynomial 89, [64, 13, 39, 23, 7, 74, 32], ⟨178, true, (64393/250000)⟩⟩, ⟨.polynomial 28, [48, 70, 80, 21, 81, 72, 62], ⟨456, true, (263079/1000000)⟩⟩]
def state57 : List Endpoint := [⟨456, true, (263079/1000000)⟩, ⟨178, true, (64393/250000)⟩, ⟨147, true, (180311/500000)⟩, ⟨148, true, (177591/1000000)⟩, ⟨567, true, (183357/1000000)⟩, ⟨278, true, (140657/1000000)⟩, ⟨47, true, (95369/500000)⟩, ⟨37, true, (38819/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨456, true, (263079/1000000)⟩, ⟨178, true, (64393/250000)⟩, ⟨147, true, (180311/500000)⟩, ⟨148, true, (177591/1000000)⟩, ⟨567, true, (183357/1000000)⟩, ⟨278, true, (140657/1000000)⟩, ⟨47, true, (95369/500000)⟩, ⟨37, true, (38819/250000)⟩, ⟨27, true, (210781/1000000)⟩, ⟨267, true, (160751/1000000)⟩, ⟨236, true, (226771/1000000)⟩, ⟨16, true, (19183/200000)⟩, ⟨146, true, (133637/500000)⟩, ⟨468, true, (19201/125000)⟩, ⟨48, true, (42189/200000)⟩, ⟨368, true, (87471/250000)⟩, ⟨467, false, (197097/1000000)⟩, ⟨268, false, (477397/1000000)⟩, ⟨147, false, (103589/250000)⟩, ⟨678, true, (57721/500000)⟩, ⟨478, true, (105673/1000000)⟩, ⟨467, true, (173081/1000000)⟩, ⟨17, false, (439947/1000000)⟩, ⟨127, true, (1043/3125)⟩, ⟨345, false, (10177/25000)⟩, ⟨128, false, (201337072831/250000000000)⟩, ⟨124, false, (210278914833/250000000000)⟩, ⟨35, false, (419883/500000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 19, 31, 32, 37, 41, 42, 43, 46, 47, 59, 60, 61, 64, 65, 66, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 100, [39, 13, 1, 41, 37, 12, 16], ⟨18, true, (465087/1000000)⟩⟩, ⟨.polynomial 101, [11, 21, 16, 36, 37, 22, 18], ⟨347, true, (152073/1000000)⟩⟩, ⟨.polynomial 38, [43, 13, 14], ⟨14, true, (456189/1000000)⟩⟩, ⟨.polynomial 102, [9, 25, 21], ⟨14, false, (132713/200000)⟩⟩, ⟨.polynomial 39, [44, 42, 8], ⟨57, true, (369357/1000000)⟩⟩, ⟨.polynomial 103, [40, 28, 7], ⟨124, true, (393691/500000)⟩⟩, ⟨.polynomial 43, [41, 15, 27], ⟨246, true, (26677/62500)⟩⟩, ⟨.polynomial 44, [41, 16, 36], ⟨127, true, (346751/1000000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (346751/1000000)⟩, ⟨246, true, (26677/62500)⟩, ⟨124, true, (393691/500000)⟩, ⟨57, true, (369357/1000000)⟩, ⟨14, false, (132713/200000)⟩, ⟨14, true, (456189/1000000)⟩, ⟨347, true, (152073/1000000)⟩, ⟨18, true, (465087/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 104, [0, 13, 9], ⟨128, true, (37249/50000)⟩⟩, ⟨.polynomial 74, [18, 14, 28], ⟨268, true, (8337/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [38, 15, 47, 18, 7, 4, 13], ⟨147, true, (365739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [39, 16, 48, 19, 52, 4, 24], ⟨467, true, (5593/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [40, 17, 49, 20, 11, 3], ⟨178, true, (6607/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [40, 45, 8, 20, 27, 46, 43], ⟨478, true, (106061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [10, 26, 25, 55, 51, 0, 1], ⟨678, true, (118893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [41, 27, 49, 8, 41], ⟨146, false, (80321/250000)⟩⟩]
def state59 : List Endpoint := [⟨146, false, (80321/250000)⟩, ⟨678, true, (118893/1000000)⟩, ⟨478, true, (106061/1000000)⟩, ⟨178, true, (6607/25000)⟩, ⟨467, true, (5593/31250)⟩, ⟨147, true, (365739/1000000)⟩, ⟨268, true, (8337/20000)⟩, ⟨128, true, (37249/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [42, 28, 50, 9, 41, 19], ⟨168, false, (143993/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [43, 6, 9, 52, 43], ⟨247, false, (64313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [44, 7, 10, 53, 44], ⟨127, false, (382377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [45, 8, 11, 54, 45], ⟨147, false, (80273/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [46, 9, 12, 55, 45, 23], ⟨178, false, (155543/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [2, 50, 30, 55, 47, 3], ⟨246, false, (92651/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, false⟩, [3, 51, 31, 56, 57, 2], ⟨467, false, (18351/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [4, 52, 32, 57, 14, 10], ⟨168, true, (245467/1000000)⟩⟩]
def state60 : List Endpoint := [⟨168, true, (245467/1000000)⟩, ⟨467, false, (18351/100000)⟩, ⟨246, false, (92651/200000)⟩, ⟨178, false, (155543/500000)⟩, ⟨147, false, (80273/200000)⟩, ⟨127, false, (382377/1000000)⟩, ⟨247, false, (64313/500000)⟩, ⟨168, false, (143993/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨168, true, (245467/1000000)⟩, ⟨467, false, (18351/100000)⟩, ⟨246, false, (92651/200000)⟩, ⟨178, false, (155543/500000)⟩, ⟨127, false, (382377/1000000)⟩, ⟨168, false, (143993/500000)⟩, ⟨146, false, (80321/250000)⟩, ⟨678, true, (118893/1000000)⟩, ⟨478, true, (106061/1000000)⟩, ⟨467, true, (5593/31250)⟩, ⟨268, true, (8337/20000)⟩, ⟨347, true, (152073/1000000)⟩, ⟨456, true, (263079/1000000)⟩, ⟨278, true, (140657/1000000)⟩, ⟨267, true, (160751/1000000)⟩, ⟨345, false, (10177/25000)⟩, ⟨28, false, (17520592899/34375000000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 22, 24, 29, 33, 48, 52, 53, 54, 55, 57, 58, 59, 61, 62, 65] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 7,8, true⟩, [4, 17, 14, 21, 13, 3], ⟨678, false, (25111/200000)⟩⟩, ⟨.polynomial 75, [23, 15, 10], ⟨246, true, (432727/1000000)⟩⟩, ⟨.polynomial 75, [4, 24, 11], ⟨267, false, (191279/1000000)⟩⟩, ⟨.polynomial 105, [24, 13, 3], ⟨128, true, (755317/1000000)⟩⟩, ⟨.polynomial 77, [15, 23, 13], ⟨346, true, (424049/1000000)⟩⟩, ⟨.polynomial 79, [0, 23, 25, 17, 20], ⟨468, true, (78489/500000)⟩⟩, ⟨.polynomial 91, [31, 13, 30, 0, 7], ⟨68, true, (139807/1000000)⟩⟩, ⟨.polynomial 92, [5, 24, 28, 16, 13], ⟨267, true, (35413/200000)⟩⟩]
def state61 : List Endpoint := [⟨267, true, (35413/200000)⟩, ⟨68, true, (139807/1000000)⟩, ⟨468, true, (78489/500000)⟩, ⟨346, true, (424049/1000000)⟩, ⟨128, true, (755317/1000000)⟩, ⟨267, false, (191279/1000000)⟩, ⟨246, true, (432727/1000000)⟩, ⟨678, false, (25111/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 92, [6, 25, 29, 17, 5], ⟨146, true, (29741/100000)⟩⟩, ⟨.polynomial 106, [7, 16, 1, 3, 10], ⟨268, true, (431821/1000000)⟩⟩, ⟨.polynomial 107, [31, 17, 0, 27, 15], ⟨267, true, (177843/1000000)⟩⟩, ⟨.polynomial 95, [2, 18, 5, 28, 12], ⟨168, true, (3403/12500)⟩⟩, ⟨.polynomial 98, [34, 19, 1, 20, 13], ⟨278, true, (81519/500000)⟩⟩, ⟨.polynomial 108, [29, 16, 36, 9, 0], ⟨18, false, (541671/1000000)⟩⟩, ⟨.polynomial 109, [7, 1, 37, 4, 30], ⟨678, true, (15439/125000)⟩⟩, ⟨.polynomial 109, [31, 14, 8, 2, 38], ⟨268, false, (221507/500000)⟩⟩]
def state62 : List Endpoint := [⟨268, false, (221507/500000)⟩, ⟨678, true, (15439/125000)⟩, ⟨18, false, (541671/1000000)⟩, ⟨278, true, (81519/500000)⟩, ⟨168, true, (3403/12500)⟩, ⟨267, true, (177843/1000000)⟩, ⟨268, true, (431821/1000000)⟩, ⟨146, true, (29741/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨268, false, (221507/500000)⟩, ⟨678, true, (15439/125000)⟩, ⟨18, false, (541671/1000000)⟩, ⟨278, true, (81519/500000)⟩, ⟨168, true, (3403/12500)⟩, ⟨68, true, (139807/1000000)⟩, ⟨128, true, (755317/1000000)⟩, ⟨678, false, (25111/200000)⟩, ⟨78, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 9, 12, 15, 39] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 110, [2, 7, 8, 4, 5], ⟨178, false, (152679/500000)⟩⟩, ⟨.polynomial 111, [7, 2, 4, 5, 0], ⟨268, true, (112717/250000)⟩⟩]
def state63 : List Endpoint := [⟨268, true, (112717/250000)⟩, ⟨178, false, (152679/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hCFQ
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact false_of_endpoints (index := areaIndex (2,6,8))
    (l := 0) (u := 2) (low := (112717/250000)) (high := (221507/500000))
    hstate63 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRmpppp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hCFQ
  exact Stage1.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppmmp
