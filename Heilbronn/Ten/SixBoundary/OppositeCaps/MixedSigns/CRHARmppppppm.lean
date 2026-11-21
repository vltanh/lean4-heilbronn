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

/-! The scalar contradiction of the HA/CR route Rmppppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,9,0) true, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,1) false) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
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
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (1,[37, 139]), (-1,[39, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 2 3 1 7
def clause : Clause := [[(-1,[123, 78]), (-1,[137, 28]), (1,[127, 38]), (-1,[237, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 1 7 9
def clause : Clause := [[(-1,[137, 89]), (1,[179, 38]), (-1,[379, 18]), (-1,[139, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (1,[136, 29]), (-1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (1,[456, 12]), (-1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 5 6 7
def clause : Clause := [[(-1,[56, 127]), (1,[567, 12]), (-1,[67, 125]), (-1,[57, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (1,[568, 12]), (-1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 5 0 2 7 8
def clause : Clause := [[(-1,[27, 458]), (-1,[278, 45]), (-1,[78, 245]), (1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [[(-1,[23, 169]), (-1,[239, 16]), (-1,[39, 126]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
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
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (1,[167, 25]), (-1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(-1,[137, 59]), (1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [[(-1,[234, 78]), (1,[347, 28]), (-1,[247, 38]), (-1,[237, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(1,[35, 178]), (-1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(-1,[15]), (1,[19]), (1,[59]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,2,3,1⟩
def clause : Clause := [[(-1,[25, 135]), (1,[35, 125]), (-1,[15, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 9 0 2 5 1
def clause : Clause := [[(-1,[25, 139]), (1,[125, 39]), (-1,[15, 239]), (-1,[12, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 8 0 2 4 5
def clause : Clause := [[(1,[24, 578]), (-1,[245, 78]), (-1,[45, 278]), (-1,[25, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 9 0 5 1 6
def clause : Clause := [[(-1,[15, 369]), (1,[156, 39]), (-1,[16, 359]), (-1,[56, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (5,4,8,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 3 4 6 9
def clause : Clause := [[(-1,[346, 59]), (1,[469, 35]), (-1,[369, 45]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (1,[157, 39]), (-1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨0,5,1,6,7⟩
def clause : Clause := [[(-1,[15, 67]), (-1,[56, 17]), (1,[57, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 5 8 0 3 4 9
def clause : Clause := [[(-1,[34, 589]), (1,[349, 58]), (-1,[49, 358]), (-1,[39, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 5 0 3 1 9
def clause : Clause := [[(-1,[13, 459]), (-1,[139, 45]), (1,[19, 345]), (1,[39, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(1,[347, 567]), (-1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 9 0 3 4 5
def clause : Clause := [[(-1,[34, 159]), (1,[345, 19]), (-1,[45, 139]), (1,[35, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,7,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    signed_clause hs C101.terms (by
      have h := p.upper_area.2
      norm_num [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 65, 82, 76, 15], ⟨13, true, (351427/1000000)⟩⟩, ⟨.polynomial 1, [80, 73, 79, 75, 10], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 2, [80, 67, 1, 71, 12], ⟨15, true, (28959/250000)⟩⟩, ⟨.polynomial 3, [86, 38, 2, 60, 16], ⟨123, true, (6331/40000)⟩⟩, ⟨.polynomial 4, [3, 34, 80, 37, 5], ⟨37, true, (28181/200000)⟩⟩, ⟨.polynomial 5, [83, 32, 74, 45, 14], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 6, [83, 34, 76, 43, 9], ⟨48, true, (19549/200000)⟩⟩, ⟨.polynomial 7, [83, 30, 72, 1, 8], ⟨59, true, (10839/100000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (10839/100000)⟩, ⟨48, true, (19549/200000)⟩, ⟨359, true, (22037/200000)⟩, ⟨37, true, (28181/200000)⟩, ⟨123, true, (6331/40000)⟩, ⟨15, true, (28959/250000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨13, true, (351427/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 84, 30, 91, 53, 3, 21], ⟨279, true, (49227/500000)⟩⟩, ⟨.polynomial 9, [5, 70, 42, 89, 64, 75, 20], ⟨127, true, (23301/200000)⟩⟩, ⟨.polynomial 10, [43, 69, 40, 76, 42, 71, 21], ⟨179, true, (136141/1000000)⟩⟩, ⟨.polynomial 11, [7, 73, 55, 87, 67, 76, 26], ⟨136, true, (152733/1000000)⟩⟩, ⟨.polynomial 12, [63, 74, 56, 85, 62, 77, 27], ⟨146, true, (2593/15625)⟩⟩, ⟨.polynomial 13, [80, 61, 74, 64, 79, 62, 32], ⟨178, true, (138433/1000000)⟩⟩, ⟨.polynomial 14, [89, 58, 86, 65, 88, 61, 31], ⟨456, true, (110613/500000)⟩⟩, ⟨.polynomial 15, [87, 5, 79, 62, 86, 59, 32], ⟨567, true, (145569/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (145569/1000000)⟩, ⟨456, true, (110613/500000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨146, true, (2593/15625)⟩, ⟨136, true, (152733/1000000)⟩, ⟨179, true, (136141/1000000)⟩, ⟨127, true, (23301/200000)⟩, ⟨279, true, (49227/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 59, 79, 63, 86, 60, 33], ⟨568, true, (180437/1000000)⟩⟩, ⟨.polynomial 17, [95, 61, 52, 98, 14, 73, 29], ⟨256, true, (21969/125000)⟩⟩, ⟨.polynomial 18, [59, 17, 79, 14, 98, 51, 20], ⟨27, true, (106303/1000000)⟩⟩, ⟨.polynomial 19, [45, 18, 80, 58, 12, 52, 21], ⟨47, true, (14937/125000)⟩⟩, ⟨.polynomial 20, [84, 52, 80, 8, 82, 53, 32], ⟨679, true, (14623/125000)⟩⟩, ⟨.polynomial 21, [2, 49, 62, 96, 82, 73, 37], ⟨457, true, (54919/500000)⟩⟩, ⟨.polynomial 22, [105, 42, 75, 90, 98, 66, 37], ⟨136, true, (172239/1000000)⟩⟩, ⟨.polynomial 23, [63, 84, 98, 54, 101, 49, 37], ⟨578, true, (2441/20000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (2441/20000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨457, true, (54919/500000)⟩, ⟨679, true, (14623/125000)⟩, ⟨47, true, (14937/125000)⟩, ⟨27, true, (106303/1000000)⟩, ⟨256, true, (21969/125000)⟩, ⟨568, true, (180437/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [105, 96, 6], ⟨25, true, (45219/125000)⟩⟩, ⟨.polynomial 25, [6, 86, 66], ⟨28, true, (292303/1000000)⟩⟩, ⟨.polynomial 26, [21, 6, 64], ⟨34, true, (353401/1000000)⟩⟩, ⟨.polynomial 27, [22, 88, 58], ⟨38, true, (65381/200000)⟩⟩, ⟨.polynomial 28, [23, 38, 58], ⟨79, false, (24217/40000)⟩⟩, ⟨.polynomial 29, [103, 101, 14], ⟨45, true, (203613/500000)⟩⟩, ⟨.polynomial 30, [104, 98, 17], ⟨14, true, (21997/62500)⟩⟩, ⟨.polynomial 31, [103, 95, 15], ⟨57, true, (331569/1000000)⟩⟩]
def state3 : List Endpoint := [⟨57, true, (331569/1000000)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨79, false, (24217/40000)⟩, ⟨38, true, (65381/200000)⟩, ⟨34, true, (353401/1000000)⟩, ⟨28, true, (292303/1000000)⟩, ⟨25, true, (45219/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 95, 15], ⟨58, true, (366437/1000000)⟩⟩, ⟨.polynomial 33, [97, 95, 12], ⟨79, true, (37873/125000)⟩⟩, ⟨.polynomial 34, [89, 25, 64], ⟨239, true, (142227/500000)⟩⟩, ⟨.polynomial 35, [84, 81, 13], ⟨245, true, (147919/500000)⟩⟩, ⟨.polynomial 36, [82, 77, 12], ⟨258, true, (6161/20000)⟩⟩, ⟨.polynomial 37, [70, 67, 26], ⟨139, true, (322141/1000000)⟩⟩, ⟨.polynomial 38, [105, 55], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 39, [121], ⟨15, true, (279/1000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (279/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨139, true, (322141/1000000)⟩, ⟨258, true, (6161/20000)⟩, ⟨245, true, (147919/500000)⟩, ⟨239, true, (142227/500000)⟩, ⟨79, true, (37873/125000)⟩, ⟨58, true, (366437/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (279/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨139, true, (322141/1000000)⟩, ⟨258, true, (6161/20000)⟩, ⟨245, true, (147919/500000)⟩, ⟨239, true, (142227/500000)⟩, ⟨79, true, (37873/125000)⟩, ⟨58, true, (366437/1000000)⟩, ⟨57, true, (331569/1000000)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨79, false, (24217/40000)⟩, ⟨38, true, (65381/200000)⟩, ⟨34, true, (353401/1000000)⟩, ⟨28, true, (292303/1000000)⟩, ⟨25, true, (45219/125000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨47, true, (14937/125000)⟩, ⟨27, true, (106303/1000000)⟩, ⟨256, true, (21969/125000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨179, true, (136141/1000000)⟩, ⟨279, true, (49227/500000)⟩, ⟨59, true, (10839/100000)⟩, ⟨48, true, (19549/200000)⟩, ⟨359, true, (22037/200000)⟩, ⟨37, true, (28181/200000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 26, 29, 31, 32, 33, 34, 35, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 94, 95, 97, 98, 101, 102, 103, 104, 105, 108, 112, 114, 116, 118, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [47, 70, 18, 19, 13, 73, 60], ⟨378, true, (62263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [48, 71, 19, 20, 2, 69, 55], ⟨157, true, (86033/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [48, 22, 85, 89, 49, 35], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [49, 23, 86, 90, 28, 72, 56], ⟨468, true, (1472/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 70, 86, 91, 90, 79, 62], ⟨356, true, (402043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [50, 71, 87, 92, 32, 79, 61], ⟨367, true, (103279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [51, 72, 88, 93, 91, 12, 9], ⟨369, true, (19021/50000)⟩⟩]
def state5 : List Endpoint := [⟨369, true, (19021/50000)⟩, ⟨367, true, (103279/1000000)⟩, ⟨356, true, (402043/1000000)⟩, ⟨468, true, (1472/15625)⟩, ⟨246, false, (597/1000)⟩, ⟨157, true, (86033/500000)⟩, ⟨378, true, (62263/500000)⟩, ⟨19, false, (249/1000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [52, 73, 89, 94, 17, 79], ⟨146, true, (88089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [53, 74, 90, 95, 17, 75, 6], ⟨567, true, (161157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [54, 75, 91, 96, 17, 13, 59], ⟨568, true, (26713/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [55, 76, 92, 97, 17, 33, 32], ⟨679, true, (37607/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [55, 75, 88, 30, 22, 16, 64], ⟨457, true, (178493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [56, 76, 89, 31, 96, 83, 8], ⟨467, true, (61991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 8, 96, 41, 94, 16, 62], ⟨169, true, (1833/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 71, 23, 41, 95, 17, 63], ⟨179, true, (179681/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (179681/1000000)⟩, ⟨169, true, (1833/15625)⟩, ⟨467, true, (61991/500000)⟩, ⟨457, true, (178493/1000000)⟩, ⟨679, true, (37607/250000)⟩, ⟨568, true, (26713/100000)⟩, ⟨567, true, (161157/1000000)⟩, ⟨146, true, (88089/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [54, 14, 92, 42, 16, 73, 65], ⟨157, true, (66189/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [54, 9, 94, 44, 27, 79, 68], ⟨456, true, (597/2500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [55, 72, 24, 44, 103, 43], ⟨357, true, (47697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [56, 73, 25, 45, 43, 78, 69], ⟨478, true, (3741/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [56, 2, 102, 103, 33, 105], ⟨36, true, (141171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [57, 3, 103, 104, 58, 79, 46], ⟨369, false, (22773/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [58, 4, 104, 105, 57, 75], ⟨146, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [58, 14, 104, 106, 99, 3, 43], ⟨678, true, (24669/250000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (24669/250000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨369, false, (22773/40000)⟩, ⟨36, true, (141171/1000000)⟩, ⟨478, true, (3741/40000)⟩, ⟨357, true, (47697/500000)⟩, ⟨456, true, (597/2500)⟩, ⟨157, true, (66189/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 12, 101, 103, 112, 97, 29], ⟨236, true, (122409/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [54, 45, 23, 80, 113, 112, 39], ⟨27, true, (15343/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [55, 46, 24, 81, 1, 91, 90], ⟨267, true, (123969/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, false⟩, [5, 15, 81, 20, 6, 111], ⟨37, true, (37239/250000)⟩⟩, ⟨.polynomial 41, [38, 68], ⟨345, true, (130641/1000000)⟩⟩, ⟨.polynomial 42, [108, 22], ⟨35, true, (703129/1000000)⟩⟩, ⟨.polynomial 43, [109, 23], ⟨39, true, (703129/1000000)⟩⟩, ⟨.polynomial 44, [5, 48, 100], ⟨24, true, (182963/500000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (182963/500000)⟩, ⟨39, true, (703129/1000000)⟩, ⟨35, true, (703129/1000000)⟩, ⟨345, true, (130641/1000000)⟩, ⟨37, true, (37239/250000)⟩, ⟨267, true, (123969/1000000)⟩, ⟨27, true, (15343/100000)⟩, ⟨236, true, (122409/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨24, true, (182963/500000)⟩, ⟨39, true, (703129/1000000)⟩, ⟨35, true, (703129/1000000)⟩, ⟨345, true, (130641/1000000)⟩, ⟨37, true, (37239/250000)⟩, ⟨267, true, (123969/1000000)⟩, ⟨27, true, (15343/100000)⟩, ⟨236, true, (122409/1000000)⟩, ⟨678, true, (24669/250000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨369, false, (22773/40000)⟩, ⟨36, true, (141171/1000000)⟩, ⟨478, true, (3741/40000)⟩, ⟨357, true, (47697/500000)⟩, ⟨456, true, (597/2500)⟩, ⟨157, true, (66189/250000)⟩, ⟨179, true, (179681/1000000)⟩, ⟨169, true, (1833/15625)⟩, ⟨467, true, (61991/500000)⟩, ⟨457, true, (178493/1000000)⟩, ⟨679, true, (37607/250000)⟩, ⟨568, true, (26713/100000)⟩, ⟨567, true, (161157/1000000)⟩, ⟨367, true, (103279/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨378, true, (62263/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨239, true, (142227/500000)⟩, ⟨25, true, (45219/125000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨47, true, (14937/125000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨359, true, (22037/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 30, 31, 32, 33, 37, 47, 48, 49, 52, 55, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [6, 77, 67], ⟨28, true, (33943/100000)⟩⟩, ⟨.polynomial 46, [5, 33, 66], ⟨34, true, (90363/250000)⟩⟩, ⟨.polynomial 47, [13, 84, 33], ⟨13, true, (40641/100000)⟩⟩, ⟨.polynomial 48, [7, 80, 28], ⟨38, true, (183241/500000)⟩⟩, ⟨.polynomial 49, [88, 87, 18], ⟨45, true, (531/1250)⟩⟩, ⟨.polynomial 50, [88, 85, 27], ⟨57, true, (347157/1000000)⟩⟩, ⟨.polynomial 51, [89, 85, 27], ⟨58, true, (45313/100000)⟩⟩, ⟨.polynomial 52, [87, 85, 27], ⟨79, true, (84107/250000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (84107/250000)⟩, ⟨58, true, (45313/100000)⟩, ⟨57, true, (347157/1000000)⟩, ⟨45, true, (531/1250)⟩, ⟨38, true, (183241/500000)⟩, ⟨13, true, (40641/100000)⟩, ⟨34, true, (90363/250000)⟩, ⟨28, true, (33943/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [80, 77, 27], ⟨245, true, (364493/1000000)⟩⟩, ⟨.polynomial 54, [81, 14, 27], ⟨246, true, (340951/1000000)⟩⟩, ⟨.polynomial 55, [15, 77, 18], ⟨268, true, (63129/200000)⟩⟩, ⟨.polynomial 56, [24, 73, 26], ⟨135, true, (9063/20000)⟩⟩, ⟨.polynomial 57, [74, 37, 45], ⟨138, true, (355959/1000000)⟩⟩, ⟨.polynomial 58, [75, 74, 29], ⟨139, true, (365681/1000000)⟩⟩, ⟨.polynomial 59, [14, 97, 44, 98, 58], ⟨26, true, (49039/500000)⟩⟩, ⟨.polynomial 1, [13, 98, 17, 99, 59], ⟨36, true, (143487/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (143487/1000000)⟩, ⟨26, true, (49039/500000)⟩, ⟨139, true, (365681/1000000)⟩, ⟨138, true, (355959/1000000)⟩, ⟨135, true, (9063/20000)⟩, ⟨268, true, (63129/200000)⟩, ⟨246, true, (340951/1000000)⟩, ⟨245, true, (364493/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [18, 80, 12, 19, 65], ⟨358, true, (135567/1000000)⟩⟩, ⟨.polynomial 61, [19, 78, 21, 52, 62], ⟨357, true, (97463/1000000)⟩⟩, ⟨.polynomial 62, [2, 79, 19, 41, 28], ⟨37, true, (15099/100000)⟩⟩, ⟨.polynomial 63, [21, 79, 14, 2, 61], ⟨345, true, (35077/250000)⟩⟩, ⟨.polynomial 5, [22, 79, 54, 0, 64], ⟨359, true, (11681/100000)⟩⟩, ⟨.polynomial 64, [16, 77, 48, 80, 57], ⟨59, true, (14543/125000)⟩⟩, ⟨.polynomial 6, [18, 82, 15, 86, 60], ⟨48, true, (35893/250000)⟩⟩, ⟨.polynomial 65, [87, 80, 10, 83, 61], ⟨148, true, (99913/1000000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (99913/1000000)⟩, ⟨48, true, (35893/250000)⟩, ⟨59, true, (14543/125000)⟩, ⟨359, true, (11681/100000)⟩, ⟨345, true, (35077/250000)⟩, ⟨37, true, (15099/100000)⟩, ⟨357, true, (97463/1000000)⟩, ⟨358, true, (135567/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [97, 107, 92, 19, 14, 51, 77], ⟨146, true, (258343/1000000)⟩⟩, ⟨.polynomial 67, [93, 19, 30, 52, 53, 108, 78], ⟨167, true, (11859/100000)⟩⟩, ⟨.polynomial 68, [88, 4, 87, 53, 12, 20, 74], ⟨179, true, (5837/31250)⟩⟩, ⟨.polynomial 69, [103, 104, 99, 23, 102, 4, 78], ⟨347, true, (99711/1000000)⟩⟩, ⟨.polynomial 14, [23, 96, 111, 101, 112, 98, 80], ⟨456, true, (7891/31250)⟩⟩, ⟨.polynomial 15, [112, 57, 109, 99, 23, 97, 81], ⟨567, true, (169699/1000000)⟩⟩, ⟨.polynomial 17, [32, 98, 18, 15, 57, 37, 77], ⟨256, true, (43633/200000)⟩⟩, ⟨.polynomial 70, [10, 37, 9, 106, 32, 100, 79], ⟨279, true, (107397/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (107397/1000000)⟩, ⟨256, true, (43633/200000)⟩, ⟨567, true, (169699/1000000)⟩, ⟨456, true, (7891/31250)⟩, ⟨347, true, (99711/1000000)⟩, ⟨179, true, (5837/31250)⟩, ⟨167, true, (11859/100000)⟩, ⟨146, true, (258343/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (107397/1000000)⟩, ⟨256, true, (43633/200000)⟩, ⟨567, true, (169699/1000000)⟩, ⟨456, true, (7891/31250)⟩, ⟨347, true, (99711/1000000)⟩, ⟨179, true, (5837/31250)⟩, ⟨167, true, (11859/100000)⟩, ⟨146, true, (258343/1000000)⟩, ⟨148, true, (99913/1000000)⟩, ⟨48, true, (35893/250000)⟩, ⟨359, true, (11681/100000)⟩, ⟨345, true, (35077/250000)⟩, ⟨37, true, (15099/100000)⟩, ⟨357, true, (97463/1000000)⟩, ⟨36, true, (143487/1000000)⟩, ⟨26, true, (49039/500000)⟩, ⟨139, true, (365681/1000000)⟩, ⟨135, true, (9063/20000)⟩, ⟨268, true, (63129/200000)⟩, ⟨246, true, (340951/1000000)⟩, ⟨245, true, (364493/1000000)⟩, ⟨79, true, (84107/250000)⟩, ⟨58, true, (45313/100000)⟩, ⟨45, true, (531/1250)⟩, ⟨13, true, (40641/100000)⟩, ⟨28, true, (33943/100000)⟩, ⟨39, true, (703129/1000000)⟩, ⟨35, true, (703129/1000000)⟩, ⟨267, true, (123969/1000000)⟩, ⟨27, true, (15343/100000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨478, true, (3741/40000)⟩, ⟨157, true, (66189/250000)⟩, ⟨169, true, (1833/15625)⟩, ⟨246, false, (597/1000)⟩, ⟨378, true, (62263/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨239, true, (142227/500000)⟩, ⟨136, true, (172239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 31, 33, 34, 37, 38, 41, 44, 47, 49, 56, 57, 58, 59, 61, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [31, 24, 77, 68, 9, 65, 40], ⟨47, true, (133393/1000000)⟩⟩, ⟨.polynomial 20, [81, 17, 22, 40, 79, 66, 51], ⟨679, true, (152431/1000000)⟩⟩, ⟨.polynomial 22, [87, 35, 40, 84, 28, 72, 55], ⟨136, true, (44631/250000)⟩⟩, ⟨.polynomial 23, [14, 80, 26, 38, 30, 34, 55], ⟨578, true, (39409/250000)⟩⟩, ⟨.polynomial 71, [21, 81, 41, 39, 28, 0, 55], ⟨178, true, (160811/1000000)⟩⟩, ⟨.polynomial 72, [34, 4, 78], ⟨24, true, (379823/1000000)⟩⟩, ⟨.polynomial 24, [21, 89, 7], ⟨25, true, (409243/1000000)⟩⟩, ⟨.polynomial 73, [22, 89, 77], ⟨12, true, (142039/500000)⟩⟩]
def state13 : List Endpoint := [⟨12, true, (142039/500000)⟩, ⟨25, true, (409243/1000000)⟩, ⟨24, true, (379823/1000000)⟩, ⟨178, true, (160811/1000000)⟩, ⟨578, true, (39409/250000)⟩, ⟨136, true, (44631/250000)⟩, ⟨679, true, (152431/1000000)⟩, ⟨47, true, (133393/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [20, 7, 12], ⟨34, true, (192047/500000)⟩⟩, ⟨.polynomial 74, [23, 91, 6], ⟨13, true, (415011/1000000)⟩⟩, ⟨.polynomial 75, [0, 58, 46], ⟨139, false, (673319/1000000)⟩⟩, ⟨.polynomial 27, [23, 88, 46], ⟨38, true, (92129/250000)⟩⟩, ⟨.polynomial 28, [24, 60, 76], ⟨79, false, (29767/50000)⟩⟩, ⟨.polynomial 29, [97, 96, 16], ⟨45, true, (27407/62500)⟩⟩, ⟨.polynomial 30, [98, 96, 21], ⟨14, true, (444343/1000000)⟩⟩, ⟨.polynomial 76, [52, 51, 74], ⟨59, true, (123/1000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (123/1000)⟩, ⟨14, true, (444343/1000000)⟩, ⟨45, true, (27407/62500)⟩, ⟨79, false, (29767/50000)⟩, ⟨38, true, (92129/250000)⟩, ⟨139, false, (673319/1000000)⟩, ⟨13, true, (415011/1000000)⟩, ⟨34, true, (192047/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [99, 96, 18], ⟨57, true, (355699/1000000)⟩⟩, ⟨.polynomial 77, [99, 97, 23], ⟨17, true, (30459/100000)⟩⟩, ⟨.polynomial 33, [98, 96, 16], ⟨79, true, (338431/1000000)⟩⟩, ⟨.polynomial 78, [94, 90, 32], ⟨235, true, (283463/1000000)⟩⟩, ⟨.polynomial 34, [95, 20, 84], ⟨239, true, (293397/1000000)⟩⟩, ⟨.polynomial 36, [92, 90, 17], ⟨258, true, (85909/250000)⟩⟩, ⟨.polynomial 79, [35, 87, 54], ⟨135, true, (455219/1000000)⟩⟩, ⟨.polynomial 37, [88, 87, 28], ⟨139, true, (23299/62500)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (23299/62500)⟩, ⟨135, true, (455219/1000000)⟩, ⟨258, true, (85909/250000)⟩, ⟨239, true, (293397/1000000)⟩, ⟨235, true, (283463/1000000)⟩, ⟨79, true, (338431/1000000)⟩, ⟨17, true, (30459/100000)⟩, ⟨57, true, (355699/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [6, 79], ⟨127, true, (87773/500000)⟩⟩, ⟨.polynomial 39, [17], ⟨15, true, (142039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [83, 99, 25, 55, 14, 100, 93], ⟨378, true, (65067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [83, 28, 110, 42, 36, 99, 90], ⟨468, true, (108989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [83, 98, 110, 43, 55, 8, 5], ⟨356, true, (206191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [84, 99, 111, 44, 41, 104, 94], ⟨367, true, (105443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [85, 100, 112, 45, 56, 9, 6], ⟨369, true, (399281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [86, 101, 113, 46, 14, 102, 63], ⟨567, true, (188237/1000000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (188237/1000000)⟩, ⟨369, true, (399281/1000000)⟩, ⟨367, true, (105443/1000000)⟩, ⟨356, true, (206191/500000)⟩, ⟨468, true, (108989/1000000)⟩, ⟨378, true, (65067/500000)⟩, ⟨15, true, (142039/500000)⟩, ⟨127, true, (87773/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [87, 102, 114, 47, 54, 10, 92], ⟨568, true, (293369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [88, 103, 115, 48, 14, 33, 38], ⟨679, true, (174937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [88, 103, 111, 63, 20, 54, 97], ⟨457, true, (195017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [89, 104, 112, 64, 119, 54, 7], ⟨467, true, (69179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [87, 7, 119, 50, 62, 20], ⟨69, true, (4737/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 8, 120, 51, 118, 13, 96], ⟨169, true, (61343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [89, 51, 21, 50, 47, 105, 101], ⟨478, true, (98623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 52, 22, 51, 120, 15, 98], ⟨179, true, (103271/500000)⟩⟩]
def state17 : List Endpoint := [⟨179, true, (103271/500000)⟩, ⟨478, true, (98623/1000000)⟩, ⟨169, true, (61343/500000)⟩, ⟨69, true, (4737/50000)⟩, ⟨467, true, (69179/500000)⟩, ⟨457, true, (195017/1000000)⟩, ⟨679, true, (174937/1000000)⟩, ⟨568, true, (293369/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨179, true, (103271/500000)⟩, ⟨478, true, (98623/1000000)⟩, ⟨169, true, (61343/500000)⟩, ⟨69, true, (4737/50000)⟩, ⟨467, true, (69179/500000)⟩, ⟨457, true, (195017/1000000)⟩, ⟨679, true, (174937/1000000)⟩, ⟨568, true, (293369/1000000)⟩, ⟨567, true, (188237/1000000)⟩, ⟨369, true, (399281/1000000)⟩, ⟨367, true, (105443/1000000)⟩, ⟨378, true, (65067/500000)⟩, ⟨15, true, (142039/500000)⟩, ⟨127, true, (87773/500000)⟩, ⟨135, true, (455219/1000000)⟩, ⟨239, true, (293397/1000000)⟩, ⟨79, true, (338431/1000000)⟩, ⟨59, true, (123/1000)⟩, ⟨14, true, (444343/1000000)⟩, ⟨45, true, (27407/62500)⟩, ⟨79, false, (29767/50000)⟩, ⟨139, false, (673319/1000000)⟩, ⟨13, true, (415011/1000000)⟩, ⟨34, true, (192047/500000)⟩, ⟨12, true, (142039/500000)⟩, ⟨25, true, (409243/1000000)⟩, ⟨24, true, (379823/1000000)⟩, ⟨178, true, (160811/1000000)⟩, ⟨578, true, (39409/250000)⟩, ⟨136, true, (44631/250000)⟩, ⟨47, true, (133393/1000000)⟩, ⟨256, true, (43633/200000)⟩, ⟨347, true, (99711/1000000)⟩, ⟨146, true, (258343/1000000)⟩, ⟨148, true, (99913/1000000)⟩, ⟨48, true, (35893/250000)⟩, ⟨359, true, (11681/100000)⟩, ⟨345, true, (35077/250000)⟩, ⟨37, true, (15099/100000)⟩, ⟨36, true, (143487/1000000)⟩, ⟨268, true, (63129/200000)⟩, ⟨28, true, (33943/100000)⟩, ⟨39, true, (703129/1000000)⟩, ⟨35, true, (703129/1000000)⟩, ⟨267, true, (123969/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 19, 21, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 44, 47, 48, 49, 50, 51, 52, 54, 58, 65, 66, 67, 68, 70, 74, 76, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [57, 11, 84, 38, 18, 76, 34], ⟨147, true, (116601/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [58, 12, 85, 39, 13, 15, 69], ⟨157, true, (269441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [58, 11, 5, 41, 21, 39, 72], ⟨456, true, (16419/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [59, 12, 6, 42, 38, 78, 72], ⟨468, true, (117057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [60, 76, 20, 42, 47, 40], ⟨357, true, (98921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [60, 2, 93, 94, 31, 30], ⟨26, true, (6647/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [61, 3, 94, 95, 29, 49], ⟨36, true, (73269/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [62, 4, 95, 96, 25, 19], ⟨16, true, (49089/500000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (49089/500000)⟩, ⟨36, true, (73269/500000)⟩, ⟨26, true, (6647/62500)⟩, ⟨357, true, (98921/1000000)⟩, ⟨468, true, (117057/1000000)⟩, ⟨456, true, (16419/62500)⟩, ⟨157, true, (269441/1000000)⟩, ⟨147, true, (116601/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [63, 5, 96, 97, 92, 9, 36], ⟨678, true, (102469/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [29, 15, 12, 95, 99, 91, 24], ⟨236, true, (7769/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [56, 14, 54, 90, 75, 99], ⟨47, false, (84949/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [59, 38, 22, 84, 101, 35, 52], ⟨27, true, (162251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [60, 39, 23, 85, 2, 90, 52], ⟨267, true, (2036/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [34, 13, 85, 86, 35, 55], ⟨37, true, (154439/1000000)⟩⟩, ⟨.polynomial 41, [33, 73], ⟨345, true, (70339/500000)⟩⟩, ⟨.polynomial 42, [101, 25], ⟨35, true, (705293/1000000)⟩⟩]
def state19 : List Endpoint := [⟨35, true, (705293/1000000)⟩, ⟨345, true, (70339/500000)⟩, ⟨37, true, (154439/1000000)⟩, ⟨267, true, (2036/15625)⟩, ⟨27, true, (162251/1000000)⟩, ⟨47, false, (84949/200000)⟩, ⟨236, true, (7769/62500)⟩, ⟨678, true, (102469/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [102, 26], ⟨39, true, (705293/1000000)⟩⟩, ⟨.polynomial 44, [5, 47, 97], ⟨24, true, (97161/250000)⟩⟩, ⟨.polynomial 80, [12, 106, 49], ⟨25, true, (417517/1000000)⟩⟩, ⟨.polynomial 81, [13, 11, 97], ⟨12, true, (29753/100000)⟩⟩, ⟨.polynomial 45, [8, 104, 97], ⟨28, true, (348251/1000000)⟩⟩, ⟨.polynomial 46, [7, 51, 53], ⟨34, true, (387543/1000000)⟩⟩, ⟨.polynomial 47, [15, 14, 51], ⟨13, true, (10581/25000)⟩⟩, ⟨.polynomial 48, [9, 107, 34], ⟨38, true, (377573/1000000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (377573/1000000)⟩, ⟨13, true, (10581/25000)⟩, ⟨34, true, (387543/1000000)⟩, ⟨28, true, (348251/1000000)⟩, ⟨12, true, (29753/100000)⟩, ⟨25, true, (417517/1000000)⟩, ⟨24, true, (97161/250000)⟩, ⟨39, true, (705293/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [113, 112, 21], ⟨45, true, (7011/15625)⟩⟩, ⟨.polynomial 82, [114, 17, 58], ⟨14, true, (449521/1000000)⟩⟩, ⟨.polynomial 50, [114, 112, 34], ⟨57, true, (374237/1000000)⟩⟩, ⟨.polynomial 51, [115, 112, 34], ⟨58, true, (479369/1000000)⟩⟩, ⟨.polynomial 83, [110, 107, 23], ⟨235, true, (284921/1000000)⟩⟩, ⟨.polynomial 53, [109, 108, 34], ⟨245, true, (381017/1000000)⟩⟩, ⟨.polynomial 84, [110, 43, 29], ⟨124, true, (125437/250000)⟩⟩, ⟨.polynomial 54, [111, 18, 35], ⟨246, true, (180831/500000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (180831/500000)⟩, ⟨124, true, (125437/250000)⟩, ⟨245, true, (381017/1000000)⟩, ⟨235, true, (284921/1000000)⟩, ⟨58, true, (479369/1000000)⟩, ⟨57, true, (374237/1000000)⟩, ⟨14, true, (449521/1000000)⟩, ⟨45, true, (7011/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨246, true, (180831/500000)⟩, ⟨124, true, (125437/250000)⟩, ⟨245, true, (381017/1000000)⟩, ⟨235, true, (284921/1000000)⟩, ⟨58, true, (479369/1000000)⟩, ⟨57, true, (374237/1000000)⟩, ⟨14, true, (449521/1000000)⟩, ⟨45, true, (7011/15625)⟩, ⟨38, true, (377573/1000000)⟩, ⟨13, true, (10581/25000)⟩, ⟨34, true, (387543/1000000)⟩, ⟨28, true, (348251/1000000)⟩, ⟨12, true, (29753/100000)⟩, ⟨25, true, (417517/1000000)⟩, ⟨24, true, (97161/250000)⟩, ⟨39, true, (705293/1000000)⟩, ⟨35, true, (705293/1000000)⟩, ⟨345, true, (70339/500000)⟩, ⟨37, true, (154439/1000000)⟩, ⟨267, true, (2036/15625)⟩, ⟨27, true, (162251/1000000)⟩, ⟨47, false, (84949/200000)⟩, ⟨236, true, (7769/62500)⟩, ⟨678, true, (102469/1000000)⟩, ⟨357, true, (98921/1000000)⟩, ⟨468, true, (117057/1000000)⟩, ⟨157, true, (269441/1000000)⟩, ⟨179, true, (103271/500000)⟩, ⟨478, true, (98623/1000000)⟩, ⟨169, true, (61343/500000)⟩, ⟨679, true, (174937/1000000)⟩, ⟨378, true, (65067/500000)⟩, ⟨15, true, (142039/500000)⟩, ⟨127, true, (87773/500000)⟩, ⟨239, true, (293397/1000000)⟩, ⟨59, true, (123/1000)⟩, ⟨139, false, (673319/1000000)⟩, ⟨178, true, (160811/1000000)⟩, ⟨359, true, (11681/100000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 30, 32, 33, 34, 38, 43, 44, 45, 47, 49, 53, 59, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [19, 71, 23], ⟨268, true, (325773/1000000)⟩⟩, ⟨.polynomial 56, [25, 68, 27], ⟨135, true, (230681/500000)⟩⟩, ⟨.polynomial 57, [69, 33, 39], ⟨138, true, (76789/200000)⟩⟩, ⟨.polynomial 58, [70, 69, 30], ⟨139, true, (196271/500000)⟩⟩, ⟨.polynomial 59, [18, 86, 17, 87, 53], ⟨26, true, (6791/62500)⟩⟩, ⟨.polynomial 1, [15, 87, 21, 88, 54], ⟨36, true, (29459/200000)⟩⟩, ⟨.polynomial 85, [0, 41, 21, 88, 59], ⟨69, true, (5969/62500)⟩⟩, ⟨.polynomial 86, [13, 89, 90, 39, 56], ⟨16, true, (24719/250000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (24719/250000)⟩, ⟨69, true, (5969/62500)⟩, ⟨36, true, (29459/200000)⟩, ⟨26, true, (6791/62500)⟩, ⟨139, true, (196271/500000)⟩, ⟨138, true, (76789/200000)⟩, ⟨135, true, (230681/500000)⟩, ⟨268, true, (325773/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [24, 77, 16, 25, 62], ⟨358, true, (71039/500000)⟩⟩, ⟨.polynomial 61, [25, 75, 27, 47, 59], ⟨357, true, (99641/1000000)⟩⟩, ⟨.polynomial 4, [19, 76, 25, 77, 46], ⟨37, true, (77937/500000)⟩⟩, ⟨.polynomial 87, [24, 9, 43, 14, 64], ⟨125, true, (156057/500000)⟩⟩, ⟨.polynomial 63, [28, 77, 19, 3, 59], ⟨345, true, (9223/62500)⟩⟩, ⟨.polynomial 5, [29, 77, 48, 0, 62], ⟨359, true, (60683/500000)⟩⟩, ⟨.polynomial 6, [22, 79, 18, 83, 57], ⟨48, true, (150111/1000000)⟩⟩, ⟨.polynomial 65, [84, 77, 12, 80, 58], ⟨148, true, (6551/62500)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (6551/62500)⟩, ⟨48, true, (150111/1000000)⟩, ⟨359, true, (60683/500000)⟩, ⟨345, true, (9223/62500)⟩, ⟨125, true, (156057/500000)⟩, ⟨37, true, (77937/500000)⟩, ⟨357, true, (99641/1000000)⟩, ⟨358, true, (71039/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [17, 98, 88, 23, 16, 48, 74], ⟨146, true, (277003/1000000)⟩⟩, ⟨.polynomial 67, [89, 22, 36, 49, 50, 99, 75], ⟨167, true, (31937/250000)⟩⟩, ⟨.polynomial 68, [85, 53, 84, 50, 14, 23, 71], ⟨179, true, (52699/250000)⟩⟩, ⟨.polynomial 88, [6, 97, 84, 8, 88, 24, 40], ⟨358, true, (148381/1000000)⟩⟩, ⟨.polynomial 69, [97, 98, 94, 28, 96, 5, 76], ⟨347, true, (51313/500000)⟩⟩, ⟨.polynomial 14, [28, 93, 103, 22, 104, 9, 78], ⟨456, true, (6773/25000)⟩⟩, ⟨.polynomial 17, [38, 94, 20, 17, 54, 44, 74], ⟨256, true, (228843/1000000)⟩⟩, ⟨.polynomial 70, [9, 43, 58, 99, 38, 96, 76], ⟨279, true, (6897/62500)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (6897/62500)⟩, ⟨256, true, (228843/1000000)⟩, ⟨456, true, (6773/25000)⟩, ⟨347, true, (51313/500000)⟩, ⟨358, true, (148381/1000000)⟩, ⟨179, true, (52699/250000)⟩, ⟨167, true, (31937/250000)⟩, ⟨146, true, (277003/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [52, 33, 102, 94, 9, 91, 66], ⟨47, true, (139683/1000000)⟩⟩, ⟨.polynomial 89, [38, 21, 57, 59, 37, 11, 75], ⟨125, true, (337591/1000000)⟩⟩, ⟨.polynomial 22, [110, 55, 60, 18, 41, 98, 81], ⟨136, true, (92091/500000)⟩⟩, ⟨.polynomial 90, [29, 105, 34, 98, 40, 55, 86], ⟨578, true, (42877/250000)⟩⟩, ⟨.polynomial 71, [26, 106, 60, 59, 37, 0, 81], ⟨178, true, (173947/1000000)⟩⟩, ⟨.polynomial 72, [49, 4, 103], ⟨24, true, (197467/500000)⟩⟩, ⟨.polynomial 24, [25, 112, 7], ⟨25, true, (430499/1000000)⟩⟩, ⟨.polynomial 73, [26, 23, 103], ⟨12, true, (75133/250000)⟩⟩]
def state25 : List Endpoint := [⟨12, true, (75133/250000)⟩, ⟨25, true, (430499/1000000)⟩, ⟨24, true, (197467/500000)⟩, ⟨178, true, (173947/1000000)⟩, ⟨578, true, (42877/250000)⟩, ⟨136, true, (92091/500000)⟩, ⟨125, true, (337591/1000000)⟩, ⟨47, true, (139683/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [21, 7, 11], ⟨34, true, (398183/1000000)⟩⟩, ⟨.polynomial 74, [27, 25, 6], ⟨13, true, (430353/1000000)⟩⟩, ⟨.polynomial 75, [0, 84, 75], ⟨139, false, (657977/1000000)⟩⟩, ⟨.polynomial 27, [24, 113, 66], ⟨38, true, (5922/15625)⟩⟩, ⟨.polynomial 28, [25, 86, 102], ⟨79, false, (73807/125000)⟩⟩, ⟨.polynomial 29, [120, 119, 15], ⟨45, true, (11423/25000)⟩⟩, ⟨.polynomial 30, [121, 30, 21], ⟨14, true, (468879/1000000)⟩⟩, ⟨.polynomial 76, [71, 80, 100], ⟨59, true, (64039/500000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (64039/500000)⟩, ⟨14, true, (468879/1000000)⟩, ⟨45, true, (11423/25000)⟩, ⟨79, false, (73807/125000)⟩, ⟨38, true, (5922/15625)⟩, ⟨139, false, (657977/1000000)⟩, ⟨13, true, (430353/1000000)⟩, ⟨34, true, (398183/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨59, true, (64039/500000)⟩, ⟨14, true, (468879/1000000)⟩, ⟨45, true, (11423/25000)⟩, ⟨79, false, (73807/125000)⟩, ⟨38, true, (5922/15625)⟩, ⟨139, false, (657977/1000000)⟩, ⟨13, true, (430353/1000000)⟩, ⟨34, true, (398183/1000000)⟩, ⟨12, true, (75133/250000)⟩, ⟨25, true, (430499/1000000)⟩, ⟨24, true, (197467/500000)⟩, ⟨178, true, (173947/1000000)⟩, ⟨578, true, (42877/250000)⟩, ⟨136, true, (92091/500000)⟩, ⟨125, true, (337591/1000000)⟩, ⟨47, true, (139683/1000000)⟩, ⟨279, true, (6897/62500)⟩, ⟨256, true, (228843/1000000)⟩, ⟨456, true, (6773/25000)⟩, ⟨347, true, (51313/500000)⟩, ⟨358, true, (148381/1000000)⟩, ⟨179, true, (52699/250000)⟩, ⟨167, true, (31937/250000)⟩, ⟨146, true, (277003/1000000)⟩, ⟨148, true, (6551/62500)⟩, ⟨48, true, (150111/1000000)⟩, ⟨359, true, (60683/500000)⟩, ⟨345, true, (9223/62500)⟩, ⟨37, true, (77937/500000)⟩, ⟨357, true, (99641/1000000)⟩, ⟨16, true, (24719/250000)⟩, ⟨69, true, (5969/62500)⟩, ⟨36, true, (29459/200000)⟩, ⟨26, true, (6791/62500)⟩, ⟨268, true, (325773/1000000)⟩, ⟨246, true, (180831/500000)⟩, ⟨245, true, (381017/1000000)⟩, ⟨58, true, (479369/1000000)⟩, ⟨57, true, (374237/1000000)⟩, ⟨28, true, (348251/1000000)⟩, ⟨39, true, (705293/1000000)⟩, ⟨35, true, (705293/1000000)⟩, ⟨267, true, (2036/15625)⟩, ⟨27, true, (162251/1000000)⟩, ⟨468, true, (117057/1000000)⟩, ⟨157, true, (269441/1000000)⟩, ⟨679, true, (174937/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 39, 40, 42, 44, 45, 51, 55, 56, 59, 60, 65, 66, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 77, [30, 87, 22], ⟨17, true, (39953/125000)⟩⟩, ⟨.polynomial 33, [88, 32, 47], ⟨79, true, (363441/1000000)⟩⟩, ⟨.polynomial 78, [85, 82, 31], ⟨235, true, (285641/1000000)⟩⟩, ⟨.polynomial 34, [86, 19, 76], ⟨239, true, (9261/31250)⟩⟩, ⟨.polynomial 36, [84, 82, 16], ⟨258, true, (89377/250000)⟩⟩, ⟨.polynomial 79, [34, 79, 50], ⟨135, true, (231041/500000)⟩⟩, ⟨.polynomial 37, [80, 79, 27], ⟨139, true, (99199/250000)⟩⟩, ⟨.polynomial 38, [6, 71], ⟨127, true, (184211/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (184211/1000000)⟩, ⟨139, true, (99199/250000)⟩, ⟨135, true, (231041/500000)⟩, ⟨258, true, (89377/250000)⟩, ⟨239, true, (9261/31250)⟩, ⟨235, true, (285641/1000000)⟩, ⟨79, true, (363441/1000000)⟩, ⟨17, true, (39953/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 91, [26, 55], ⟨145, true, (12967/100000)⟩⟩, ⟨.polynomial 39, [17], ⟨15, true, (75133/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [76, 91, 25, 53, 14, 92, 86], ⟨378, true, (32887/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [75, 90, 41, 44, 52, 8, 5], ⟨356, true, (419923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [76, 91, 42, 45, 40, 95, 86], ⟨367, true, (106491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [77, 92, 43, 46, 53, 9, 6], ⟨369, true, (409283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [78, 93, 44, 47, 52, 94, 59], ⟨567, true, (197581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [79, 94, 45, 48, 52, 10, 84], ⟨568, true, (75979/250000)⟩⟩]
def state28 : List Endpoint := [⟨568, true, (75979/250000)⟩, ⟨567, true, (197581/1000000)⟩, ⟨369, true, (409283/1000000)⟩, ⟨367, true, (106491/1000000)⟩, ⟨356, true, (419923/1000000)⟩, ⟨378, true, (32887/250000)⟩, ⟨15, true, (75133/250000)⟩, ⟨145, true, (12967/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [80, 95, 46, 49, 14, 32, 37], ⟨679, true, (189841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [80, 95, 102, 60, 19, 53, 89], ⟨457, true, (200793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [81, 96, 103, 61, 108, 53, 62], ⟨467, true, (144361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [80, 7, 108, 51, 59, 19], ⟨69, true, (48179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 8, 109, 52, 108, 13, 88], ⟨169, true, (62617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 50, 59, 49, 46, 97, 93], ⟨478, true, (24873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 51, 60, 50, 110, 15, 90], ⟨179, true, (222711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [82, 12, 108, 51, 24, 100, 47], ⟨147, true, (60669/250000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (60669/250000)⟩, ⟨179, true, (222711/1000000)⟩, ⟨478, true, (24873/250000)⟩, ⟨169, true, (62617/500000)⟩, ⟨69, true, (48179/500000)⟩, ⟨467, true, (144361/1000000)⟩, ⟨457, true, (200793/1000000)⟩, ⟨679, true, (189841/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [83, 13, 109, 52, 14, 18, 93], ⟨157, true, (54903/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [83, 11, 5, 57, 27, 52, 96], ⟨456, true, (276723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [84, 12, 6, 58, 51, 102, 96], ⟨468, true, (120849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [85, 100, 25, 55, 68, 53], ⟨357, true, (100687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [85, 2, 117, 118, 38, 37], ⟨26, true, (55627/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [86, 3, 118, 119, 36, 70], ⟨36, true, (148729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [87, 4, 119, 120, 31, 20], ⟨16, true, (103703/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [88, 5, 120, 121, 87, 22], ⟨146, false, (133133/250000)⟩⟩]
def state30 : List Endpoint := [⟨146, false, (133133/250000)⟩, ⟨16, true, (103703/1000000)⟩, ⟨36, true, (148729/1000000)⟩, ⟨26, true, (55627/500000)⟩, ⟨357, true, (100687/1000000)⟩, ⟨468, true, (120849/1000000)⟩, ⟨456, true, (276723/1000000)⟩, ⟨157, true, (54903/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨146, false, (133133/250000)⟩, ⟨16, true, (103703/1000000)⟩, ⟨36, true, (148729/1000000)⟩, ⟨26, true, (55627/500000)⟩, ⟨357, true, (100687/1000000)⟩, ⟨468, true, (120849/1000000)⟩, ⟨456, true, (276723/1000000)⟩, ⟨157, true, (54903/200000)⟩, ⟨147, true, (60669/250000)⟩, ⟨179, true, (222711/1000000)⟩, ⟨478, true, (24873/250000)⟩, ⟨169, true, (62617/500000)⟩, ⟨69, true, (48179/500000)⟩, ⟨467, true, (144361/1000000)⟩, ⟨457, true, (200793/1000000)⟩, ⟨679, true, (189841/1000000)⟩, ⟨568, true, (75979/250000)⟩, ⟨567, true, (197581/1000000)⟩, ⟨369, true, (409283/1000000)⟩, ⟨367, true, (106491/1000000)⟩, ⟨378, true, (32887/250000)⟩, ⟨15, true, (75133/250000)⟩, ⟨127, true, (184211/1000000)⟩, ⟨239, true, (9261/31250)⟩, ⟨59, true, (64039/500000)⟩, ⟨79, false, (73807/125000)⟩, ⟨139, false, (657977/1000000)⟩, ⟨13, true, (430353/1000000)⟩, ⟨12, true, (75133/250000)⟩, ⟨178, true, (173947/1000000)⟩, ⟨578, true, (42877/250000)⟩, ⟨136, true, (92091/500000)⟩, ⟨125, true, (337591/1000000)⟩, ⟨47, true, (139683/1000000)⟩, ⟨256, true, (228843/1000000)⟩, ⟨347, true, (51313/500000)⟩, ⟨358, true, (148381/1000000)⟩, ⟨146, true, (277003/1000000)⟩, ⟨359, true, (60683/500000)⟩, ⟨268, true, (325773/1000000)⟩, ⟨28, true, (348251/1000000)⟩, ⟨39, true, (705293/1000000)⟩, ⟨267, true, (2036/15625)⟩, ⟨246, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 28, 32, 35, 37, 38, 40, 43, 44, 45, 46, 47, 49, 51, 52, 55, 58, 66, 71, 72, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [52, 6, 83, 84, 79, 10, 30], ⟨678, true, (13057/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [26, 16, 13, 82, 86, 78, 24], ⟨236, true, (125029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [45, 15, 44, 77, 63, 86], ⟨47, false, (417423/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [48, 32, 23, 72, 88, 31, 43], ⟨27, true, (166969/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [49, 33, 24, 73, 2, 77, 43], ⟨267, true, (4139/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [31, 14, 73, 74, 32, 46], ⟨37, true, (80257/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [32, 15, 74, 75, 62, 27, 30], ⟨57, false, (284071/500000)⟩⟩, ⟨.polynomial 42, [88, 26], ⟨35, true, (706341/1000000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (706341/1000000)⟩, ⟨57, false, (284071/500000)⟩, ⟨37, true, (80257/500000)⟩, ⟨267, true, (4139/31250)⟩, ⟨27, true, (166969/1000000)⟩, ⟨47, false, (417423/1000000)⟩, ⟨236, true, (125029/1000000)⟩, ⟨678, true, (13057/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [89, 27], ⟨39, true, (706341/1000000)⟩⟩, ⟨.polynomial 44, [5, 42, 84], ⟨24, true, (99913/250000)⟩⟩, ⟨.polynomial 80, [13, 93, 44], ⟨25, true, (433097/1000000)⟩⟩, ⟨.polynomial 81, [14, 12, 84], ⟨12, true, (307957/1000000)⟩⟩, ⟨.polynomial 45, [8, 91, 84], ⟨28, true, (352969/1000000)⟩⟩, ⟨.polynomial 46, [7, 46, 48], ⟨34, true, (402823/1000000)⟩⟩, ⟨.polynomial 47, [16, 15, 45], ⟨13, true, (218307/500000)⟩⟩, ⟨.polynomial 48, [9, 94, 35], ⟨38, true, (192531/500000)⟩⟩]
def state32 : List Endpoint := [⟨38, true, (192531/500000)⟩, ⟨13, true, (218307/500000)⟩, ⟨34, true, (402823/1000000)⟩, ⟨28, true, (352969/1000000)⟩, ⟨12, true, (307957/1000000)⟩, ⟨25, true, (433097/1000000)⟩, ⟨24, true, (99913/250000)⟩, ⟨39, true, (706341/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [100, 99, 22], ⟨45, true, (462723/1000000)⟩⟩, ⟨.polynomial 82, [101, 18, 54], ⟨14, true, (236853/500000)⟩⟩, ⟨.polynomial 50, [101, 99, 35], ⟨57, true, (383581/1000000)⟩⟩, ⟨.polynomial 51, [102, 99, 35], ⟨58, true, (122479/250000)⟩⟩, ⟨.polynomial 53, [95, 94, 34], ⟨245, true, (386793/1000000)⟩⟩, ⟨.polynomial 84, [96, 43, 29], ⟨124, true, (519887/1000000)⟩⟩, ⟨.polynomial 54, [97, 17, 35], ⟨246, true, (369809/1000000)⟩⟩, ⟨.polynomial 55, [18, 95, 22], ⟨268, true, (20619/62500)⟩⟩]
def state33 : List Endpoint := [⟨268, true, (20619/62500)⟩, ⟨246, true, (369809/1000000)⟩, ⟨124, true, (519887/1000000)⟩, ⟨245, true, (386793/1000000)⟩, ⟨58, true, (122479/250000)⟩, ⟨57, true, (383581/1000000)⟩, ⟨14, true, (236853/500000)⟩, ⟨45, true, (462723/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 92, [59, 93, 32], ⟨134, true, (219151/500000)⟩⟩, ⟨.polynomial 56, [29, 94, 32], ⟨135, true, (234101/500000)⟩⟩, ⟨.polynomial 57, [95, 46, 55], ⟨138, true, (79699/200000)⟩⟩, ⟨.polynomial 58, [96, 95, 36], ⟨139, true, (408711/1000000)⟩⟩, ⟨.polynomial 59, [18, 111, 17, 112, 80], ⟨26, true, (1403/12500)⟩⟩, ⟨.polynomial 1, [15, 112, 21, 113, 81], ⟨36, true, (18687/125000)⟩⟩, ⟨.polynomial 85, [0, 54, 21, 113, 86], ⟨69, true, (96791/1000000)⟩⟩, ⟨.polynomial 86, [13, 114, 115, 52, 83], ⟨16, true, (104353/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (104353/1000000)⟩, ⟨69, true, (96791/1000000)⟩, ⟨36, true, (18687/125000)⟩, ⟨26, true, (1403/12500)⟩, ⟨139, true, (408711/1000000)⟩, ⟨138, true, (79699/200000)⟩, ⟨135, true, (234101/500000)⟩, ⟨134, true, (219151/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [24, 100, 26, 70, 85], ⟨357, true, (50737/500000)⟩⟩, ⟨.polynomial 4, [18, 101, 24, 102, 59], ⟨37, true, (161547/1000000)⟩⟩, ⟨.polynomial 63, [26, 101, 17, 70, 84], ⟨345, true, (479/3125)⟩⟩, ⟨.polynomial 5, [27, 101, 59, 0, 87], ⟨359, true, (61827/500000)⟩⟩, ⟨.polynomial 6, [20, 103, 16, 107, 82], ⟨48, true, (15327/100000)⟩⟩, ⟨.polynomial 65, [108, 101, 10, 104, 83], ⟨148, true, (26841/250000)⟩⟩, ⟨.polynomial 66, [16, 121, 111, 21, 15, 59, 98], ⟨146, true, (29351/100000)⟩⟩, ⟨.polynomial 67, [112, 20, 34, 60, 61, 122, 99], ⟨167, true, (16777/125000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (16777/125000)⟩, ⟨146, true, (29351/100000)⟩, ⟨148, true, (26841/250000)⟩, ⟨48, true, (15327/100000)⟩, ⟨359, true, (61827/500000)⟩, ⟨345, true, (479/3125)⟩, ⟨37, true, (161547/1000000)⟩, ⟨357, true, (50737/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨167, true, (16777/125000)⟩, ⟨146, true, (29351/100000)⟩, ⟨148, true, (26841/250000)⟩, ⟨48, true, (15327/100000)⟩, ⟨359, true, (61827/500000)⟩, ⟨345, true, (479/3125)⟩, ⟨37, true, (161547/1000000)⟩, ⟨357, true, (50737/500000)⟩, ⟨16, true, (104353/1000000)⟩, ⟨69, true, (96791/1000000)⟩, ⟨36, true, (18687/125000)⟩, ⟨26, true, (1403/12500)⟩, ⟨139, true, (408711/1000000)⟩, ⟨135, true, (234101/500000)⟩, ⟨134, true, (219151/500000)⟩, ⟨268, true, (20619/62500)⟩, ⟨246, true, (369809/1000000)⟩, ⟨124, true, (519887/1000000)⟩, ⟨245, true, (386793/1000000)⟩, ⟨58, true, (122479/250000)⟩, ⟨57, true, (383581/1000000)⟩, ⟨45, true, (462723/1000000)⟩, ⟨38, true, (192531/500000)⟩, ⟨13, true, (218307/500000)⟩, ⟨28, true, (352969/1000000)⟩, ⟨12, true, (307957/1000000)⟩, ⟨25, true, (433097/1000000)⟩, ⟨39, true, (706341/1000000)⟩, ⟨35, true, (706341/1000000)⟩, ⟨57, false, (284071/500000)⟩, ⟨27, true, (166969/1000000)⟩, ⟨47, false, (417423/1000000)⟩, ⟨236, true, (125029/1000000)⟩, ⟨146, false, (133133/250000)⟩, ⟨468, true, (120849/1000000)⟩, ⟨157, true, (54903/200000)⟩, ⟨147, true, (60669/250000)⟩, ⟨478, true, (24873/250000)⟩, ⟨169, true, (62617/500000)⟩, ⟨679, true, (189841/1000000)⟩, ⟨369, true, (409283/1000000)⟩, ⟨378, true, (32887/250000)⟩, ⟨15, true, (75133/250000)⟩, ⟨239, true, (9261/31250)⟩, ⟨59, true, (64039/500000)⟩, ⟨125, true, (337591/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 33, 36, 37, 38, 40, 45, 47, 48, 50, 51, 55, 58, 60, 61, 63, 64, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [71, 44, 70, 42, 12, 20, 58], ⟨179, true, (112171/500000)⟩⟩, ⟨.polynomial 88, [6, 82, 70, 7, 74, 21, 32], ⟨358, true, (77801/500000)⟩⟩, ⟨.polynomial 69, [82, 83, 79, 24, 81, 5, 62], ⟨347, true, (52193/500000)⟩⟩, ⟨.polynomial 14, [24, 78, 88, 20, 89, 48, 64], ⟨456, true, (283287/1000000)⟩⟩, ⟨.polynomial 17, [32, 79, 17, 15, 46, 36, 61], ⟨256, true, (29511/125000)⟩⟩, ⟨.polynomial 70, [9, 35, 49, 84, 32, 81, 63], ⟨279, true, (112091/1000000)⟩⟩, ⟨.polynomial 19, [43, 29, 87, 20, 9, 77, 53], ⟨47, true, (142689/1000000)⟩⟩, ⟨.polynomial 89, [33, 19, 49, 50, 32, 11, 62], ⟨125, true, (181189/500000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (181189/500000)⟩, ⟨47, true, (142689/1000000)⟩, ⟨279, true, (112091/1000000)⟩, ⟨256, true, (29511/125000)⟩, ⟨456, true, (283287/1000000)⟩, ⟨347, true, (52193/500000)⟩, ⟨358, true, (77801/500000)⟩, ⟨179, true, (112171/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 93, [50, 48, 16, 12, 93, 20, 63], ⟨156, true, (25901/125000)⟩⟩, ⟨.polynomial 22, [96, 47, 52, 17, 36, 84, 68], ⟨136, true, (18809/100000)⟩⟩, ⟨.polynomial 90, [28, 91, 31, 84, 36, 47, 73], ⟨578, true, (44237/250000)⟩⟩, ⟨.polynomial 71, [24, 92, 53, 52, 34, 0, 69], ⟨178, true, (182927/1000000)⟩⟩, ⟨.polynomial 72, [42, 5, 89], ⟨24, true, (201329/500000)⟩⟩, ⟨.polynomial 24, [24, 98, 8], ⟨25, true, (27583/62500)⟩⟩, ⟨.polynomial 73, [25, 22, 89], ⟨12, true, (309593/1000000)⟩⟩, ⟨.polynomial 26, [21, 8, 12], ⟨34, true, (204311/500000)⟩⟩]
def state37 : List Endpoint := [⟨34, true, (204311/500000)⟩, ⟨12, true, (309593/1000000)⟩, ⟨25, true, (27583/62500)⟩, ⟨24, true, (201329/500000)⟩, ⟨178, true, (182927/1000000)⟩, ⟨578, true, (44237/250000)⟩, ⟨136, true, (18809/100000)⟩, ⟨156, true, (25901/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [26, 24, 6], ⟨13, true, (441939/1000000)⟩⟩, ⟨.polynomial 75, [0, 72, 63], ⟨139, false, (646391/1000000)⟩⟩, ⟨.polynomial 27, [24, 99, 59], ⟨38, true, (77219/200000)⟩⟩, ⟨.polynomial 28, [25, 74, 89], ⟨79, false, (584783/1000000)⟩⟩, ⟨.polynomial 29, [106, 105, 16], ⟨45, true, (469287/1000000)⟩⟩, ⟨.polynomial 30, [107, 29, 22], ⟨14, true, (490863/1000000)⟩⟩, ⟨.polynomial 76, [64, 68, 87], ⟨59, true, (36133/250000)⟩⟩, ⟨.polynomial 77, [31, 106, 23], ⟨17, true, (331569/1000000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (331569/1000000)⟩, ⟨59, true, (36133/250000)⟩, ⟨14, true, (490863/1000000)⟩, ⟨45, true, (469287/1000000)⟩, ⟨79, false, (584783/1000000)⟩, ⟨38, true, (77219/200000)⟩, ⟨139, false, (646391/1000000)⟩, ⟨13, true, (441939/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [107, 33, 63], ⟨79, true, (23727/62500)⟩⟩, ⟨.polynomial 78, [104, 101, 32], ⟨235, true, (143737/500000)⟩⟩, ⟨.polynomial 34, [105, 20, 96], ⟨239, true, (298091/1000000)⟩⟩, ⟨.polynomial 36, [103, 101, 16], ⟨258, true, (90737/250000)⟩⟩, ⟨.polynomial 94, [25, 99, 64], ⟨134, true, (220031/500000)⟩⟩, ⟨.polynomial 79, [36, 100, 64], ⟨135, true, (468989/1000000)⟩⟩, ⟨.polynomial 37, [101, 100, 29], ⟨139, true, (205171/500000)⟩⟩, ⟨.polynomial 38, [7, 92], ⟨127, true, (38219/200000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (38219/200000)⟩, ⟨139, true, (205171/500000)⟩, ⟨135, true, (468989/1000000)⟩, ⟨134, true, (220031/500000)⟩, ⟨258, true, (90737/250000)⟩, ⟨239, true, (298091/1000000)⟩, ⟨235, true, (143737/500000)⟩, ⟨79, true, (23727/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 95, [11, 61], ⟨457, true, (208659/1000000)⟩⟩, ⟨.polynomial 91, [29, 66], ⟨145, true, (135819/1000000)⟩⟩, ⟨.polynomial 39, [19], ⟨15, true, (309593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [98, 112, 28, 65, 16, 113, 108], ⟨378, true, (16563/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [97, 111, 44, 47, 64, 10, 6], ⟨356, true, (424361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [98, 112, 45, 48, 43, 116, 108], ⟨367, true, (26927/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [99, 113, 46, 49, 65, 11, 7], ⟨369, true, (207381/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [100, 114, 47, 50, 59, 115, 74], ⟨567, true, (202359/1000000)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (202359/1000000)⟩, ⟨369, true, (207381/500000)⟩, ⟨367, true, (26927/250000)⟩, ⟨356, true, (424361/1000000)⟩, ⟨378, true, (16563/125000)⟩, ⟨15, true, (309593/1000000)⟩, ⟨145, true, (135819/1000000)⟩, ⟨457, true, (208659/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨567, true, (202359/1000000)⟩, ⟨369, true, (207381/500000)⟩, ⟨367, true, (26927/250000)⟩, ⟨356, true, (424361/1000000)⟩, ⟨378, true, (16563/125000)⟩, ⟨15, true, (309593/1000000)⟩, ⟨145, true, (135819/1000000)⟩, ⟨457, true, (208659/1000000)⟩, ⟨127, true, (38219/200000)⟩, ⟨139, true, (205171/500000)⟩, ⟨135, true, (468989/1000000)⟩, ⟨134, true, (220031/500000)⟩, ⟨258, true, (90737/250000)⟩, ⟨239, true, (298091/1000000)⟩, ⟨79, true, (23727/62500)⟩, ⟨59, true, (36133/250000)⟩, ⟨14, true, (490863/1000000)⟩, ⟨45, true, (469287/1000000)⟩, ⟨79, false, (584783/1000000)⟩, ⟨139, false, (646391/1000000)⟩, ⟨13, true, (441939/1000000)⟩, ⟨34, true, (204311/500000)⟩, ⟨12, true, (309593/1000000)⟩, ⟨25, true, (27583/62500)⟩, ⟨24, true, (201329/500000)⟩, ⟨178, true, (182927/1000000)⟩, ⟨578, true, (44237/250000)⟩, ⟨136, true, (18809/100000)⟩, ⟨156, true, (25901/125000)⟩, ⟨125, true, (181189/500000)⟩, ⟨47, true, (142689/1000000)⟩, ⟨279, true, (112091/1000000)⟩, ⟨256, true, (29511/125000)⟩, ⟨347, true, (52193/500000)⟩, ⟨358, true, (77801/500000)⟩, ⟨179, true, (112171/500000)⟩, ⟨146, true, (29351/100000)⟩, ⟨148, true, (26841/250000)⟩, ⟨48, true, (15327/100000)⟩, ⟨359, true, (61827/500000)⟩, ⟨345, true, (479/3125)⟩, ⟨37, true, (161547/1000000)⟩, ⟨357, true, (50737/500000)⟩, ⟨16, true, (104353/1000000)⟩, ⟨36, true, (18687/125000)⟩, ⟨26, true, (1403/12500)⟩, ⟨268, true, (20619/62500)⟩, ⟨246, true, (369809/1000000)⟩, ⟨58, true, (122479/250000)⟩, ⟨57, true, (383581/1000000)⟩, ⟨28, true, (352969/1000000)⟩, ⟨39, true, (706341/1000000)⟩, ⟨35, true, (706341/1000000)⟩, ⟨27, true, (166969/1000000)⟩, ⟨468, true, (120849/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55, 56, 59, 60, 64, 67, 68, 70, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [70, 84, 43, 45, 48, 12, 75], ⟨568, true, (309297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [71, 85, 44, 46, 15, 32, 36], ⟨679, true, (198569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [71, 85, 91, 55, 96, 49, 56], ⟨467, true, (29407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [70, 6, 96, 47, 54, 18], ⟨69, true, (99597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 7, 97, 48, 96, 13, 78], ⟨169, true, (126671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 47, 54, 46, 43, 87, 83], ⟨478, true, (99977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 48, 55, 47, 98, 15, 80], ⟨179, true, (115939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [72, 11, 96, 48, 23, 18, 44], ⟨147, true, (15647/62500)⟩⟩]
def state41 : List Endpoint := [⟨147, true, (15647/62500)⟩, ⟨179, true, (115939/500000)⟩, ⟨478, true, (99977/1000000)⟩, ⟨169, true, (126671/1000000)⟩, ⟨69, true, (99597/1000000)⟩, ⟨467, true, (29407/200000)⟩, ⟨679, true, (198569/1000000)⟩, ⟨568, true, (309297/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [73, 12, 97, 49, 13, 18, 83], ⟨157, true, (138941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [73, 10, 5, 53, 26, 49, 86], ⟨456, true, (143049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 11, 6, 54, 48, 92, 86], ⟨468, true, (61391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [75, 90, 25, 52, 63, 50], ⟨357, true, (6379/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [75, 2, 105, 106, 36, 35], ⟨26, true, (56877/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [76, 3, 106, 107, 34, 65], ⟨36, true, (150277/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [77, 4, 107, 108, 30, 19], ⟨16, true, (107887/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [78, 5, 108, 109, 77, 21], ⟨146, false, (531703/1000000)⟩⟩]
def state42 : List Endpoint := [⟨146, false, (531703/1000000)⟩, ⟨16, true, (107887/1000000)⟩, ⟨36, true, (150277/1000000)⟩, ⟨26, true, (56877/500000)⟩, ⟨357, true, (6379/62500)⟩, ⟨468, true, (61391/500000)⟩, ⟨456, true, (143049/500000)⟩, ⟨157, true, (138941/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [79, 6, 109, 110, 105, 10, 42], ⟨678, true, (21051/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 15, 13, 108, 112, 105, 30], ⟨236, true, (7851/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [77, 25, 103, 104, 102, 54, 46], ⟨167, true, (67709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [77, 11, 27, 105, 91, 35], ⟨47, false, (41427/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [76, 45, 24, 100, 115, 42, 70], ⟨27, true, (5301/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [77, 46, 25, 101, 3, 105, 67], ⟨267, true, (133577/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [41, 15, 101, 102, 42, 73], ⟨37, true, (165209/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [42, 16, 102, 103, 90, 28, 38], ⟨57, false, (17467/31250)⟩⟩]
def state43 : List Endpoint := [⟨57, false, (17467/31250)⟩, ⟨37, true, (165209/1000000)⟩, ⟨267, true, (133577/1000000)⟩, ⟨27, true, (5301/31250)⟩, ⟨47, false, (41427/100000)⟩, ⟨167, true, (67709/500000)⟩, ⟨236, true, (7851/62500)⟩, ⟨678, true, (21051/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨57, false, (17467/31250)⟩, ⟨37, true, (165209/1000000)⟩, ⟨267, true, (133577/1000000)⟩, ⟨27, true, (5301/31250)⟩, ⟨47, false, (41427/100000)⟩, ⟨167, true, (67709/500000)⟩, ⟨236, true, (7851/62500)⟩, ⟨678, true, (21051/200000)⟩, ⟨146, false, (531703/1000000)⟩, ⟨16, true, (107887/1000000)⟩, ⟨36, true, (150277/1000000)⟩, ⟨26, true, (56877/500000)⟩, ⟨357, true, (6379/62500)⟩, ⟨468, true, (61391/500000)⟩, ⟨456, true, (143049/500000)⟩, ⟨157, true, (138941/500000)⟩, ⟨147, true, (15647/62500)⟩, ⟨179, true, (115939/500000)⟩, ⟨478, true, (99977/1000000)⟩, ⟨169, true, (126671/1000000)⟩, ⟨467, true, (29407/200000)⟩, ⟨679, true, (198569/1000000)⟩, ⟨568, true, (309297/1000000)⟩, ⟨567, true, (202359/1000000)⟩, ⟨369, true, (207381/500000)⟩, ⟨367, true, (26927/250000)⟩, ⟨378, true, (16563/125000)⟩, ⟨15, true, (309593/1000000)⟩, ⟨457, true, (208659/1000000)⟩, ⟨127, true, (38219/200000)⟩, ⟨239, true, (298091/1000000)⟩, ⟨59, true, (36133/250000)⟩, ⟨139, false, (646391/1000000)⟩, ⟨178, true, (182927/1000000)⟩, ⟨136, true, (18809/100000)⟩, ⟨125, true, (181189/500000)⟩, ⟨47, true, (142689/1000000)⟩, ⟨256, true, (29511/125000)⟩, ⟨347, true, (52193/500000)⟩, ⟨358, true, (77801/500000)⟩, ⟨146, true, (29351/100000)⟩, ⟨359, true, (61827/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 37, 39, 43, 49, 51, 53, 54, 56, 57, 58, 60, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 42, [78, 25], ⟨35, true, (353779/500000)⟩⟩, ⟨.polynomial 43, [79, 26], ⟨39, true, (353779/500000)⟩⟩, ⟨.polynomial 44, [5, 38, 75], ⟨24, true, (405321/1000000)⟩⟩, ⟨.polynomial 80, [14, 83, 40], ⟨25, true, (221421/500000)⟩⟩, ⟨.polynomial 81, [15, 13, 75], ⟨12, true, (314641/1000000)⟩⟩, ⟨.polynomial 45, [8, 81, 75], ⟨28, true, (22227/62500)⟩⟩, ⟨.polynomial 46, [7, 42, 44], ⟨34, true, (103071/250000)⟩⟩, ⟨.polynomial 47, [17, 16, 41], ⟨13, true, (223127/500000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (223127/500000)⟩, ⟨34, true, (103071/250000)⟩, ⟨28, true, (22227/62500)⟩, ⟨12, true, (314641/1000000)⟩, ⟨25, true, (221421/500000)⟩, ⟨24, true, (405321/1000000)⟩, ⟨39, true, (353779/500000)⟩, ⟨35, true, (353779/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [9, 84, 34], ⟨38, true, (390713/1000000)⟩⟩, ⟨.polynomial 49, [90, 89, 23], ⟨45, true, (236049/500000)⟩⟩, ⟨.polynomial 82, [91, 19, 50], ⟨14, true, (494397/1000000)⟩⟩, ⟨.polynomial 50, [91, 89, 34], ⟨57, true, (388359/1000000)⟩⟩, ⟨.polynomial 51, [92, 89, 34], ⟨58, true, (495297/1000000)⟩⟩, ⟨.polynomial 96, [22, 91, 18], ⟨17, true, (67261/200000)⟩⟩, ⟨.polynomial 53, [87, 86, 42], ⟨245, true, (394659/1000000)⟩⟩, ⟨.polynomial 84, [88, 44, 31], ⟨124, true, (534447/1000000)⟩⟩]
def state45 : List Endpoint := [⟨124, true, (534447/1000000)⟩, ⟨245, true, (394659/1000000)⟩, ⟨17, true, (67261/200000)⟩, ⟨58, true, (495297/1000000)⟩, ⟨57, true, (388359/1000000)⟩, ⟨14, true, (494397/1000000)⟩, ⟨45, true, (236049/500000)⟩, ⟨38, true, (390713/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 54, [89, 18, 36], ⟨246, true, (93403/250000)⟩⟩, ⟨.polynomial 55, [19, 87, 24], ⟨268, true, (41479/125000)⟩⟩, ⟨.polynomial 92, [56, 85, 34], ⟨134, true, (223869/500000)⟩⟩, ⟨.polynomial 97, [57, 44, 39], ⟨346, true, (359129/1000000)⟩⟩, ⟨.polynomial 56, [32, 87, 35], ⟨135, true, (236473/500000)⟩⟩, ⟨.polynomial 57, [88, 47, 54], ⟨138, true, (408431/1000000)⟩⟩, ⟨.polynomial 58, [89, 88, 39], ⟨139, true, (208939/500000)⟩⟩, ⟨.polynomial 59, [20, 103, 19, 104, 73], ⟨26, true, (114317/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (114317/1000000)⟩, ⟨139, true, (208939/500000)⟩, ⟨138, true, (408431/1000000)⟩, ⟨135, true, (236473/500000)⟩, ⟨346, true, (359129/1000000)⟩, ⟨134, true, (223869/500000)⟩, ⟨268, true, (41479/125000)⟩, ⟨246, true, (93403/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 1, [17, 104, 23, 105, 74], ⟨36, true, (30187/200000)⟩⟩, ⟨.polynomial 85, [0, 56, 23, 105, 79], ⟨69, true, (99963/1000000)⟩⟩, ⟨.polynomial 86, [15, 106, 107, 53, 76], ⟨16, true, (108363/1000000)⟩⟩, ⟨.polynomial 61, [26, 93, 28, 68, 78], ⟨357, true, (51369/500000)⟩⟩, ⟨.polynomial 4, [20, 94, 26, 95, 60], ⟨37, true, (33201/200000)⟩⟩, ⟨.polynomial 63, [28, 94, 19, 68, 77], ⟨345, true, (31777/200000)⟩⟩, ⟨.polynomial 5, [29, 94, 61, 0, 80], ⟨359, true, (128647/1000000)⟩⟩, ⟨.polynomial 6, [22, 96, 18, 100, 75], ⟨48, true, (155203/1000000)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (155203/1000000)⟩, ⟨359, true, (128647/1000000)⟩, ⟨345, true, (31777/200000)⟩, ⟨37, true, (33201/200000)⟩, ⟨357, true, (51369/500000)⟩, ⟨16, true, (108363/1000000)⟩, ⟨69, true, (99963/1000000)⟩, ⟨36, true, (30187/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [101, 94, 10, 97, 76], ⟨148, true, (21821/200000)⟩⟩, ⟨.polynomial 66, [17, 113, 104, 23, 16, 60, 91], ⟨146, true, (303299/1000000)⟩⟩, ⟨.polynomial 67, [105, 22, 36, 61, 63, 114, 92], ⟨167, true, (69017/500000)⟩⟩, ⟨.polynomial 98, [15, 66, 59, 25, 103, 115, 89], ⟨469, true, (30537/100000)⟩⟩, ⟨.polynomial 68, [103, 67, 102, 63, 13, 24, 90], ⟨179, true, (233339/1000000)⟩⟩, ⟨.polynomial 88, [7, 113, 102, 8, 106, 25, 41], ⟨358, true, (80059/500000)⟩⟩, ⟨.polynomial 14, [28, 109, 118, 22, 119, 73, 95], ⟨456, true, (146871/500000)⟩⟩, ⟨.polynomial 17, [38, 110, 18, 15, 66, 45, 92], ⟨256, true, (120273/500000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (120273/500000)⟩, ⟨456, true, (146871/500000)⟩, ⟨358, true, (80059/500000)⟩, ⟨179, true, (233339/1000000)⟩, ⟨469, true, (30537/100000)⟩, ⟨167, true, (69017/500000)⟩, ⟨146, true, (303299/1000000)⟩, ⟨148, true, (21821/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨256, true, (120273/500000)⟩, ⟨456, true, (146871/500000)⟩, ⟨358, true, (80059/500000)⟩, ⟨179, true, (233339/1000000)⟩, ⟨469, true, (30537/100000)⟩, ⟨167, true, (69017/500000)⟩, ⟨146, true, (303299/1000000)⟩, ⟨148, true, (21821/200000)⟩, ⟨48, true, (155203/1000000)⟩, ⟨359, true, (128647/1000000)⟩, ⟨345, true, (31777/200000)⟩, ⟨37, true, (33201/200000)⟩, ⟨357, true, (51369/500000)⟩, ⟨16, true, (108363/1000000)⟩, ⟨69, true, (99963/1000000)⟩, ⟨36, true, (30187/200000)⟩, ⟨26, true, (114317/1000000)⟩, ⟨139, true, (208939/500000)⟩, ⟨135, true, (236473/500000)⟩, ⟨134, true, (223869/500000)⟩, ⟨268, true, (41479/125000)⟩, ⟨246, true, (93403/250000)⟩, ⟨245, true, (394659/1000000)⟩, ⟨17, true, (67261/200000)⟩, ⟨58, true, (495297/1000000)⟩, ⟨57, true, (388359/1000000)⟩, ⟨45, true, (236049/500000)⟩, ⟨13, true, (223127/500000)⟩, ⟨28, true, (22227/62500)⟩, ⟨12, true, (314641/1000000)⟩, ⟨25, true, (221421/500000)⟩, ⟨39, true, (353779/500000)⟩, ⟨35, true, (353779/500000)⟩, ⟨57, false, (17467/31250)⟩, ⟨27, true, (5301/31250)⟩, ⟨146, false, (531703/1000000)⟩, ⟨468, true, (61391/500000)⟩, ⟨147, true, (15647/62500)⟩, ⟨478, true, (99977/1000000)⟩, ⟨169, true, (126671/1000000)⟩, ⟨679, true, (198569/1000000)⟩, ⟨378, true, (16563/125000)⟩, ⟨15, true, (309593/1000000)⟩, ⟨239, true, (298091/1000000)⟩, ⟨59, true, (36133/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 28, 30, 32, 34, 35, 36, 38, 39, 40, 43, 48, 53, 56, 58, 59, 61, 66, 67, 70, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 70, [9, 34, 44, 78, 31, 75, 57], ⟨279, true, (28827/250000)⟩⟩, ⟨.polynomial 19, [39, 28, 80, 20, 9, 71, 47], ⟨47, true, (5837/40000)⟩⟩, ⟨.polynomial 99, [28, 43, 70, 13, 10, 14, 53], ⟨347, true, (4287/40000)⟩⟩, ⟨.polynomial 89, [33, 20, 45, 46, 32, 12, 57], ⟨125, true, (378657/1000000)⟩⟩, ⟨.polynomial 100, [46, 73, 27, 13, 29, 21, 58], ⟨157, true, (279203/1000000)⟩⟩, ⟨.polynomial 22, [90, 44, 48, 18, 36, 79, 63], ⟨136, true, (190911/1000000)⟩⟩, ⟨.polynomial 90, [28, 85, 32, 79, 36, 44, 68], ⟨578, true, (180989/1000000)⟩⟩, ⟨.polynomial 71, [25, 86, 49, 48, 34, 0, 64], ⟨178, true, (47283/250000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (47283/250000)⟩, ⟨578, true, (180989/1000000)⟩, ⟨136, true, (190911/1000000)⟩, ⟨157, true, (279203/1000000)⟩, ⟨125, true, (378657/1000000)⟩, ⟨347, true, (4287/40000)⟩, ⟨47, true, (5837/40000)⟩, ⟨279, true, (28827/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 72, [42, 6, 84], ⟨24, true, (408557/1000000)⟩⟩, ⟨.polynomial 24, [25, 92, 9], ⟨25, true, (447863/1000000)⟩⟩, ⟨.polynomial 73, [26, 23, 84], ⟨12, true, (1973/6250)⟩⟩, ⟨.polynomial 26, [22, 9, 8], ⟨34, true, (83821/200000)⟩⟩, ⟨.polynomial 74, [27, 25, 6], ⟨13, true, (450209/1000000)⟩⟩, ⟨.polynomial 75, [0, 67, 58], ⟨139, false, (638121/1000000)⟩⟩, ⟨.polynomial 27, [25, 93, 55], ⟨38, true, (391509/1000000)⟩⟩, ⟨.polynomial 28, [26, 69, 84], ⟨79, false, (23213/40000)⟩⟩]
def state50 : List Endpoint := [⟨79, false, (23213/40000)⟩, ⟨38, true, (391509/1000000)⟩, ⟨139, false, (638121/1000000)⟩, ⟨13, true, (450209/1000000)⟩, ⟨34, true, (83821/200000)⟩, ⟨12, true, (1973/6250)⟩, ⟨25, true, (447863/1000000)⟩, ⟨24, true, (408557/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [100, 99, 17], ⟨45, true, (239871/500000)⟩⟩, ⟨.polynomial 30, [101, 30, 23], ⟨14, true, (252331/500000)⟩⟩, ⟨.polynomial 76, [60, 63, 82], ⟨59, true, (153593/1000000)⟩⟩, ⟨.polynomial 77, [32, 100, 24], ⟨17, true, (339397/1000000)⟩⟩, ⟨.polynomial 33, [101, 34, 60], ⟨79, true, (97883/250000)⟩⟩, ⟨.polynomial 78, [99, 96, 33], ⟨235, true, (144369/500000)⟩⟩, ⟨.polynomial 34, [100, 21, 91], ⟨239, true, (75327/250000)⟩⟩, ⟨.polynomial 36, [98, 96, 16], ⟨258, true, (366989/1000000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (366989/1000000)⟩, ⟨239, true, (75327/250000)⟩, ⟨235, true, (144369/500000)⟩, ⟨79, true, (97883/250000)⟩, ⟨17, true, (339397/1000000)⟩, ⟨59, true, (153593/1000000)⟩, ⟨14, true, (252331/500000)⟩, ⟨45, true, (239871/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 94, [21, 94, 61], ⟨134, true, (450527/1000000)⟩⟩, ⟨.polynomial 79, [37, 95, 20], ⟨135, true, (474941/1000000)⟩⟩, ⟨.polynomial 37, [96, 95, 29], ⟨139, true, (419339/1000000)⟩⟩, ⟨.polynomial 38, [7, 87], ⟨127, true, (195607/1000000)⟩⟩, ⟨.polynomial 95, [11, 61], ⟨457, true, (217621/1000000)⟩⟩, ⟨.polynomial 91, [30, 64], ⟨145, true, (141069/1000000)⟩⟩, ⟨.polynomial 39, [19], ⟨15, true, (1973/6250)⟩⟩, ⟨.polynomial 101, [5], ⟨345, false, (525059/1000000)⟩⟩]
def state52 : List Endpoint := [⟨345, false, (525059/1000000)⟩, ⟨15, true, (1973/6250)⟩, ⟨145, true, (141069/1000000)⟩, ⟨457, true, (217621/1000000)⟩, ⟨127, true, (195607/1000000)⟩, ⟨139, true, (419339/1000000)⟩, ⟨135, true, (474941/1000000)⟩, ⟨134, true, (450527/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [94, 108, 30, 66, 17, 109, 104], ⟨378, true, (133233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [93, 107, 46, 49, 65, 11, 7], ⟨356, true, (427721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [94, 108, 47, 50, 45, 112, 104], ⟨367, true, (21733/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [95, 109, 48, 51, 66, 12, 8], ⟨369, true, (419613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [96, 110, 49, 52, 61, 111, 31], ⟨567, true, (205491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [97, 111, 50, 53, 61, 13, 102], ⟨568, true, (78209/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [98, 112, 51, 54, 17, 37, 41], ⟨679, true, (12857/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [98, 112, 118, 73, 123, 60, 75], ⟨467, true, (148379/1000000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (148379/1000000)⟩, ⟨679, true, (12857/62500)⟩, ⟨568, true, (78209/250000)⟩, ⟨567, true, (205491/1000000)⟩, ⟨369, true, (419613/1000000)⟩, ⟨367, true, (21733/200000)⟩, ⟨356, true, (427721/1000000)⟩, ⟨378, true, (133233/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨467, true, (148379/1000000)⟩, ⟨679, true, (12857/62500)⟩, ⟨568, true, (78209/250000)⟩, ⟨567, true, (205491/1000000)⟩, ⟨369, true, (419613/1000000)⟩, ⟨367, true, (21733/200000)⟩, ⟨356, true, (427721/1000000)⟩, ⟨378, true, (133233/1000000)⟩, ⟨345, false, (525059/1000000)⟩, ⟨15, true, (1973/6250)⟩, ⟨145, true, (141069/1000000)⟩, ⟨457, true, (217621/1000000)⟩, ⟨127, true, (195607/1000000)⟩, ⟨139, true, (419339/1000000)⟩, ⟨135, true, (474941/1000000)⟩, ⟨134, true, (450527/1000000)⟩, ⟨239, true, (75327/250000)⟩, ⟨79, true, (97883/250000)⟩, ⟨59, true, (153593/1000000)⟩, ⟨14, true, (252331/500000)⟩, ⟨45, true, (239871/500000)⟩, ⟨79, false, (23213/40000)⟩, ⟨139, false, (638121/1000000)⟩, ⟨13, true, (450209/1000000)⟩, ⟨34, true, (83821/200000)⟩, ⟨12, true, (1973/6250)⟩, ⟨25, true, (447863/1000000)⟩, ⟨24, true, (408557/1000000)⟩, ⟨178, true, (47283/250000)⟩, ⟨136, true, (190911/1000000)⟩, ⟨125, true, (378657/1000000)⟩, ⟨347, true, (4287/40000)⟩, ⟨47, true, (5837/40000)⟩, ⟨256, true, (120273/500000)⟩, ⟨358, true, (80059/500000)⟩, ⟨469, true, (30537/100000)⟩, ⟨167, true, (69017/500000)⟩, ⟨146, true, (303299/1000000)⟩, ⟨148, true, (21821/200000)⟩, ⟨48, true, (155203/1000000)⟩, ⟨359, true, (128647/1000000)⟩, ⟨345, true, (31777/200000)⟩, ⟨37, true, (33201/200000)⟩, ⟨357, true, (51369/500000)⟩, ⟨36, true, (30187/200000)⟩, ⟨268, true, (41479/125000)⟩, ⟨57, true, (388359/1000000)⟩, ⟨28, true, (22227/62500)⟩, ⟨39, true, (353779/500000)⟩, ⟨35, true, (353779/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 60, 65, 68, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [62, 6, 88, 44, 48, 18], ⟨69, true, (25381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 7, 89, 45, 88, 14, 70], ⟨169, true, (63813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 45, 48, 44, 41, 79, 75], ⟨478, true, (100291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 46, 49, 45, 90, 16, 72], ⟨179, true, (47519/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [64, 11, 88, 46, 23, 19, 42], ⟨147, true, (256811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [65, 12, 89, 47, 14, 19, 75], ⟨157, true, (28039/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [65, 10, 5, 50, 26, 47, 78], ⟨456, true, (73579/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [66, 11, 6, 51, 46, 84, 78], ⟨468, true, (124097/1000000)⟩⟩]
def state54 : List Endpoint := [⟨468, true, (124097/1000000)⟩, ⟨456, true, (73579/250000)⟩, ⟨157, true, (28039/100000)⟩, ⟨147, true, (256811/1000000)⟩, ⟨179, true, (47519/200000)⟩, ⟨478, true, (100291/1000000)⟩, ⟨169, true, (63813/500000)⟩, ⟨69, true, (25381/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [67, 82, 25, 50, 57, 48], ⟨357, true, (103843/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [67, 2, 97, 98, 36, 35], ⟨26, true, (11543/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 3, 98, 99, 34, 59], ⟨36, true, (75927/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [69, 4, 99, 100, 30, 20], ⟨16, true, (110567/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [70, 5, 100, 101, 69, 22], ⟨146, false, (132749/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [70, 50, 1, 102, 97, 10, 41], ⟨678, true, (105943/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 15, 13, 100, 104, 97, 30], ⟨236, true, (63191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [68, 10, 27, 96, 82, 34], ⟨47, false, (204627/500000)⟩⟩]
def state55 : List Endpoint := [⟨47, false, (204627/500000)⟩, ⟨236, true, (63191/500000)⟩, ⟨678, true, (105943/1000000)⟩, ⟨146, false, (132749/250000)⟩, ⟨16, true, (110567/1000000)⟩, ⟨36, true, (75927/500000)⟩, ⟨26, true, (11543/100000)⟩, ⟨357, true, (103843/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [67, 44, 23, 91, 106, 41, 63], ⟨27, true, (34279/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [68, 45, 24, 92, 2, 96, 62], ⟨267, true, (6717/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [40, 14, 92, 93, 41, 66], ⟨37, true, (168733/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [41, 15, 93, 94, 81, 28, 37], ⟨57, false, (552621/1000000)⟩⟩, ⟨.polynomial 42, [106, 25], ⟨35, true, (141703/200000)⟩⟩, ⟨.polynomial 43, [107, 26], ⟨39, true, (141703/200000)⟩⟩, ⟨.polynomial 44, [5, 54, 103], ⟨24, true, (5129/12500)⟩⟩, ⟨.polynomial 80, [13, 111, 56], ⟨25, true, (28061/62500)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (28061/62500)⟩, ⟨24, true, (5129/12500)⟩, ⟨39, true, (141703/200000)⟩, ⟨35, true, (141703/200000)⟩, ⟨57, false, (552621/1000000)⟩, ⟨37, true, (168733/1000000)⟩, ⟨267, true, (6717/50000)⟩, ⟨27, true, (34279/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 81, [14, 12, 103], ⟨12, true, (318997/1000000)⟩⟩, ⟨.polynomial 46, [6, 57, 56], ⟨34, true, (421833/1000000)⟩⟩, ⟨.polynomial 47, [15, 14, 55], ⟨13, true, (113333/250000)⟩⟩, ⟨.polynomial 49, [116, 115, 20], ⟨45, true, (120079/250000)⟩⟩, ⟨.polynomial 82, [117, 16, 65], ⟨14, true, (253433/500000)⟩⟩, ⟨.polynomial 102, [118, 28, 64], ⟨49, true, (249947/500000)⟩⟩, ⟨.polynomial 50, [118, 116, 33], ⟨57, true, (391491/1000000)⟩⟩, ⟨.polynomial 51, [119, 116, 33], ⟨58, true, (124709/250000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (124709/250000)⟩, ⟨57, true, (391491/1000000)⟩, ⟨49, true, (249947/500000)⟩, ⟨14, true, (253433/500000)⟩, ⟨45, true, (120079/250000)⟩, ⟨13, true, (113333/250000)⟩, ⟨34, true, (421833/1000000)⟩, ⟨12, true, (318997/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨58, true, (124709/250000)⟩, ⟨57, true, (391491/1000000)⟩, ⟨49, true, (249947/500000)⟩, ⟨14, true, (253433/500000)⟩, ⟨45, true, (120079/250000)⟩, ⟨13, true, (113333/250000)⟩, ⟨34, true, (421833/1000000)⟩, ⟨12, true, (318997/1000000)⟩, ⟨25, true, (28061/62500)⟩, ⟨24, true, (5129/12500)⟩, ⟨39, true, (141703/200000)⟩, ⟨35, true, (141703/200000)⟩, ⟨57, false, (552621/1000000)⟩, ⟨37, true, (168733/1000000)⟩, ⟨267, true, (6717/50000)⟩, ⟨27, true, (34279/200000)⟩, ⟨47, false, (204627/500000)⟩, ⟨236, true, (63191/500000)⟩, ⟨678, true, (105943/1000000)⟩, ⟨146, false, (132749/250000)⟩, ⟨16, true, (110567/1000000)⟩, ⟨357, true, (103843/1000000)⟩, ⟨468, true, (124097/1000000)⟩, ⟨157, true, (28039/100000)⟩, ⟨147, true, (256811/1000000)⟩, ⟨179, true, (47519/200000)⟩, ⟨478, true, (100291/1000000)⟩, ⟨169, true, (63813/500000)⟩, ⟨467, true, (148379/1000000)⟩, ⟨679, true, (12857/62500)⟩, ⟨369, true, (419613/1000000)⟩, ⟨367, true, (21733/200000)⟩, ⟨378, true, (133233/1000000)⟩, ⟨345, false, (525059/1000000)⟩, ⟨15, true, (1973/6250)⟩, ⟨457, true, (217621/1000000)⟩, ⟨127, true, (195607/1000000)⟩, ⟨239, true, (75327/250000)⟩, ⟨59, true, (153593/1000000)⟩, ⟨139, false, (638121/1000000)⟩, ⟨178, true, (47283/250000)⟩, ⟨125, true, (378657/1000000)⟩, ⟨347, true, (4287/40000)⟩, ⟨358, true, (80059/500000)⟩, ⟨167, true, (69017/500000)⟩, ⟨359, true, (128647/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 30, 32, 33, 36, 37, 39, 40, 41, 43, 44, 48, 50, 54, 60, 62, 63, 66, 68, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 96, [20, 82, 44], ⟨17, true, (341601/1000000)⟩⟩, ⟨.polynomial 53, [78, 77, 36], ⟨245, true, (403621/1000000)⟩⟩, ⟨.polynomial 84, [79, 38, 26], ⟨124, true, (272709/500000)⟩⟩, ⟨.polynomial 54, [80, 17, 31], ⟨246, true, (375719/1000000)⟩⟩, ⟨.polynomial 55, [18, 78, 22], ⟨268, true, (333283/1000000)⟩⟩, ⟨.polynomial 92, [47, 76, 29], ⟨134, true, (228493/500000)⟩⟩, ⟨.polynomial 97, [48, 37, 34], ⟨346, true, (364219/1000000)⟩⟩, ⟨.polynomial 56, [28, 78, 30], ⟨135, true, (477233/1000000)⟩⟩]
def state58 : List Endpoint := [⟨135, true, (477233/1000000)⟩, ⟨346, true, (364219/1000000)⟩, ⟨134, true, (228493/500000)⟩, ⟨268, true, (333283/1000000)⟩, ⟨246, true, (375719/1000000)⟩, ⟨124, true, (272709/500000)⟩, ⟨245, true, (403621/1000000)⟩, ⟨17, true, (341601/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [79, 40, 48], ⟨138, true, (83073/200000)⟩⟩, ⟨.polynomial 58, [80, 79, 34], ⟨139, true, (84719/200000)⟩⟩, ⟨.polynomial 59, [19, 94, 18, 95, 64], ⟨26, true, (57909/500000)⟩⟩, ⟨.polynomial 1, [17, 95, 22, 96, 65], ⟨36, true, (152351/1000000)⟩⟩, ⟨.polynomial 85, [0, 50, 22, 96, 70], ⟨69, true, (101873/1000000)⟩⟩, ⟨.polynomial 86, [16, 97, 98, 47, 67], ⟨16, true, (6929/62500)⟩⟩, ⟨.polynomial 61, [25, 84, 27, 59, 69], ⟨357, true, (104367/1000000)⟩⟩, ⟨.polynomial 4, [20, 85, 25, 86, 54], ⟨37, true, (10583/62500)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (10583/62500)⟩, ⟨357, true, (104367/1000000)⟩, ⟨16, true, (6929/62500)⟩, ⟨69, true, (101873/1000000)⟩, ⟨36, true, (152351/1000000)⟩, ⟨26, true, (57909/500000)⟩, ⟨139, true, (84719/200000)⟩, ⟨138, true, (83073/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 103, [22, 85, 20, 89, 49], ⟨48, true, (159791/1000000)⟩⟩, ⟨.polynomial 63, [28, 86, 21, 60, 69], ⟨345, true, (4073/25000)⟩⟩, ⟨.polynomial 5, [29, 86, 56, 0, 72], ⟨359, true, (131761/1000000)⟩⟩, ⟨.polynomial 65, [92, 85, 10, 88, 67], ⟨148, true, (110319/1000000)⟩⟩, ⟨.polynomial 66, [17, 104, 95, 24, 16, 54, 82], ⟨146, true, (62029/200000)⟩⟩, ⟨.polynomial 67, [96, 22, 35, 55, 57, 105, 83], ⟨167, true, (8787/62500)⟩⟩, ⟨.polynomial 98, [15, 60, 52, 26, 94, 106, 80], ⟨469, true, (316521/1000000)⟩⟩, ⟨.polynomial 68, [94, 61, 93, 57, 13, 24, 81], ⟨179, true, (238993/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (238993/1000000)⟩, ⟨469, true, (316521/1000000)⟩, ⟨167, true, (8787/62500)⟩, ⟨146, true, (62029/200000)⟩, ⟨148, true, (110319/1000000)⟩, ⟨359, true, (131761/1000000)⟩, ⟨345, true, (4073/25000)⟩, ⟨48, true, (159791/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 88, [6, 104, 93, 8, 97, 25, 40], ⟨358, true, (10279/62500)⟩⟩, ⟨.polynomial 14, [29, 100, 109, 22, 110, 66, 86], ⟨456, true, (301353/1000000)⟩⟩, ⟨.polynomial 15, [110, 62, 108, 67, 27, 101, 87], ⟨567, true, (207231/1000000)⟩⟩, ⟨.polynomial 17, [38, 102, 19, 16, 61, 44, 84], ⟨256, true, (122017/500000)⟩⟩, ⟨.polynomial 104, [18, 17, 111, 45, 38, 103, 85], ⟨269, true, (9599/50000)⟩⟩, ⟨.polynomial 70, [10, 44, 67, 108, 39, 105, 87], ⟨279, true, (58619/500000)⟩⟩, ⟨.polynomial 19, [56, 35, 110, 24, 13, 101, 77], ⟨47, true, (74511/500000)⟩⟩, ⟨.polynomial 105, [14, 101, 98, 15, 33, 63, 82], ⟨347, true, (27727/250000)⟩⟩]
def state61 : List Endpoint := [⟨347, true, (27727/250000)⟩, ⟨47, true, (74511/500000)⟩, ⟨279, true, (58619/500000)⟩, ⟨269, true, (9599/50000)⟩, ⟨256, true, (122017/500000)⟩, ⟨567, true, (207231/1000000)⟩, ⟨456, true, (301353/1000000)⟩, ⟨358, true, (10279/62500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨347, true, (27727/250000)⟩, ⟨47, true, (74511/500000)⟩, ⟨279, true, (58619/500000)⟩, ⟨269, true, (9599/50000)⟩, ⟨256, true, (122017/500000)⟩, ⟨567, true, (207231/1000000)⟩, ⟨456, true, (301353/1000000)⟩, ⟨358, true, (10279/62500)⟩, ⟨179, true, (238993/1000000)⟩, ⟨469, true, (316521/1000000)⟩, ⟨167, true, (8787/62500)⟩, ⟨146, true, (62029/200000)⟩, ⟨148, true, (110319/1000000)⟩, ⟨359, true, (131761/1000000)⟩, ⟨48, true, (159791/1000000)⟩, ⟨37, true, (10583/62500)⟩, ⟨357, true, (104367/1000000)⟩, ⟨16, true, (6929/62500)⟩, ⟨69, true, (101873/1000000)⟩, ⟨36, true, (152351/1000000)⟩, ⟨26, true, (57909/500000)⟩, ⟨139, true, (84719/200000)⟩, ⟨135, true, (477233/1000000)⟩, ⟨268, true, (333283/1000000)⟩, ⟨246, true, (375719/1000000)⟩, ⟨245, true, (403621/1000000)⟩, ⟨17, true, (341601/1000000)⟩, ⟨58, true, (124709/250000)⟩, ⟨57, true, (391491/1000000)⟩, ⟨45, true, (120079/250000)⟩, ⟨13, true, (113333/250000)⟩, ⟨12, true, (318997/1000000)⟩, ⟨25, true, (28061/62500)⟩, ⟨39, true, (141703/200000)⟩, ⟨35, true, (141703/200000)⟩, ⟨57, false, (552621/1000000)⟩, ⟨27, true, (34279/200000)⟩, ⟨146, false, (132749/250000)⟩, ⟨468, true, (124097/1000000)⟩, ⟨147, true, (256811/1000000)⟩, ⟨478, true, (100291/1000000)⟩, ⟨169, true, (63813/500000)⟩, ⟨679, true, (12857/62500)⟩, ⟨378, true, (133233/1000000)⟩, ⟨15, true, (1973/6250)⟩, ⟨239, true, (75327/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 30, 31, 32, 33, 36, 37, 39, 40, 42, 43, 44, 47, 51, 54, 56, 58, 59, 61, 64, 66, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 89, [32, 21, 44, 45, 31, 13, 55], ⟨125, true, (48749/125000)⟩⟩, ⟨.polynomial 100, [45, 71, 27, 14, 29, 22, 56], ⟨157, true, (143091/500000)⟩⟩, ⟨.polynomial 22, [88, 43, 47, 19, 35, 77, 61], ⟨136, true, (38627/200000)⟩⟩, ⟨.polynomial 90, [28, 83, 32, 77, 35, 43, 66], ⟨578, true, (184397/1000000)⟩⟩, ⟨.polynomial 71, [26, 84, 48, 47, 34, 0, 62], ⟨178, true, (96997/500000)⟩⟩, ⟨.polynomial 72, [41, 6, 82], ⟨24, true, (413417/1000000)⟩⟩, ⟨.polynomial 24, [26, 90, 10], ⟨25, true, (113213/250000)⟩⟩, ⟨.polynomial 73, [27, 24, 82], ⟨12, true, (159841/500000)⟩⟩]
def state62 : List Endpoint := [⟨12, true, (159841/500000)⟩, ⟨25, true, (113213/250000)⟩, ⟨24, true, (413417/1000000)⟩, ⟨178, true, (96997/500000)⟩, ⟨578, true, (184397/1000000)⟩, ⟨136, true, (38627/200000)⟩, ⟨157, true, (143091/500000)⟩, ⟨125, true, (48749/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 106, [28, 26, 11], ⟨29, true, (409671/1000000)⟩⟩, ⟨.polynomial 26, [24, 10, 9], ⟨34, true, (214629/500000)⟩⟩, ⟨.polynomial 74, [29, 27, 7], ⟨13, true, (9127/20000)⟩⟩, ⟨.polynomial 75, [0, 66, 57], ⟨139, false, (31599/50000)⟩⟩, ⟨.polynomial 27, [27, 92, 55], ⟨38, true, (395561/1000000)⟩⟩, ⟨.polynomial 28, [28, 68, 83], ⟨79, false, (288501/500000)⟩⟩, ⟨.polynomial 29, [99, 98, 20], ⟨45, true, (487353/1000000)⟩⟩, ⟨.polynomial 30, [100, 32, 26], ⟨14, true, (514009/1000000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (514009/1000000)⟩, ⟨45, true, (487353/1000000)⟩, ⟨79, false, (288501/500000)⟩, ⟨38, true, (395561/1000000)⟩, ⟨139, false, (31599/50000)⟩, ⟨13, true, (9127/20000)⟩, ⟨34, true, (214629/500000)⟩, ⟨29, true, (409671/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 76, [60, 62, 81], ⟨59, true, (499/3125)⟩⟩, ⟨.polynomial 31, [101, 99, 22], ⟨57, true, (393231/1000000)⟩⟩, ⟨.polynomial 77, [35, 100, 28], ⟨17, true, (43057/125000)⟩⟩, ⟨.polynomial 33, [101, 37, 61], ⟨79, true, (80117/200000)⟩⟩, ⟨.polynomial 78, [99, 96, 36], ⟨235, true, (290367/1000000)⟩⟩, ⟨.polynomial 34, [100, 23, 91], ⟨239, true, (151619/500000)⟩⟩, ⟨.polynomial 36, [98, 96, 18], ⟨258, true, (370397/1000000)⟩⟩, ⟨.polynomial 94, [23, 94, 62], ⟨134, true, (460719/1000000)⟩⟩]
def state64 : List Endpoint := [⟨134, true, (460719/1000000)⟩, ⟨258, true, (370397/1000000)⟩, ⟨239, true, (151619/500000)⟩, ⟨235, true, (290367/1000000)⟩, ⟨79, true, (80117/200000)⟩, ⟨17, true, (43057/125000)⟩, ⟨57, true, (393231/1000000)⟩, ⟨59, true, (499/3125)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 79, [40, 95, 22], ⟨135, true, (483549/1000000)⟩⟩, ⟨.polynomial 37, [96, 95, 33], ⟨139, true, (424993/1000000)⟩⟩, ⟨.polynomial 38, [7, 87], ⟨127, true, (198523/1000000)⟩⟩, ⟨.polynomial 95, [12, 62], ⟨457, true, (112043/500000)⟩⟩, ⟨.polynomial 91, [34, 65], ⟨145, true, (144933/1000000)⟩⟩, ⟨.polynomial 39, [21], ⟨15, true, (159841/500000)⟩⟩, ⟨.polynomial 101, [5], ⟨345, false, (516451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [94, 108, 32, 67, 18, 109, 104], ⟨378, true, (133779/1000000)⟩⟩]
def state65 : List Endpoint := [⟨378, true, (133779/1000000)⟩, ⟨345, false, (516451/1000000)⟩, ⟨15, true, (159841/500000)⟩, ⟨145, true, (144933/1000000)⟩, ⟨457, true, (112043/500000)⟩, ⟨127, true, (198523/1000000)⟩, ⟨139, true, (424993/1000000)⟩, ⟨135, true, (483549/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [93, 107, 49, 52, 66, 11, 7], ⟨356, true, (107929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [94, 108, 50, 53, 48, 112, 104], ⟨367, true, (54689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [95, 109, 51, 54, 67, 12, 8], ⟨369, true, (211369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [96, 110, 52, 55, 17, 111, 33], ⟨567, true, (104523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [97, 111, 53, 56, 63, 13, 102], ⟨568, true, (78837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [98, 112, 54, 57, 17, 39, 45], ⟨679, true, (105287/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [98, 112, 118, 74, 123, 62, 76], ⟨467, true, (149221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [97, 6, 123, 58, 72, 22], ⟨69, true, (25733/250000)⟩⟩]
def state66 : List Endpoint := [⟨69, true, (25733/250000)⟩, ⟨467, true, (149221/1000000)⟩, ⟨679, true, (105287/500000)⟩, ⟨568, true, (78837/250000)⟩, ⟨567, true, (104523/500000)⟩, ⟨369, true, (211369/500000)⟩, ⟨367, true, (54689/500000)⟩, ⟨356, true, (107929/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨69, true, (25733/250000)⟩, ⟨467, true, (149221/1000000)⟩, ⟨679, true, (105287/500000)⟩, ⟨568, true, (78837/250000)⟩, ⟨567, true, (104523/500000)⟩, ⟨369, true, (211369/500000)⟩, ⟨367, true, (54689/500000)⟩, ⟨356, true, (107929/250000)⟩, ⟨378, true, (133779/1000000)⟩, ⟨345, false, (516451/1000000)⟩, ⟨15, true, (159841/500000)⟩, ⟨145, true, (144933/1000000)⟩, ⟨457, true, (112043/500000)⟩, ⟨127, true, (198523/1000000)⟩, ⟨139, true, (424993/1000000)⟩, ⟨134, true, (460719/1000000)⟩, ⟨239, true, (151619/500000)⟩, ⟨79, true, (80117/200000)⟩, ⟨57, true, (393231/1000000)⟩, ⟨59, true, (499/3125)⟩, ⟨14, true, (514009/1000000)⟩, ⟨45, true, (487353/1000000)⟩, ⟨79, false, (288501/500000)⟩, ⟨139, false, (31599/50000)⟩, ⟨13, true, (9127/20000)⟩, ⟨34, true, (214629/500000)⟩, ⟨29, true, (409671/1000000)⟩, ⟨12, true, (159841/500000)⟩, ⟨25, true, (113213/250000)⟩, ⟨24, true, (413417/1000000)⟩, ⟨178, true, (96997/500000)⟩, ⟨136, true, (38627/200000)⟩, ⟨157, true, (143091/500000)⟩, ⟨125, true, (48749/125000)⟩, ⟨347, true, (27727/250000)⟩, ⟨47, true, (74511/500000)⟩, ⟨256, true, (122017/500000)⟩, ⟨456, true, (301353/1000000)⟩, ⟨358, true, (10279/62500)⟩, ⟨469, true, (316521/1000000)⟩, ⟨167, true, (8787/62500)⟩, ⟨146, true, (62029/200000)⟩, ⟨148, true, (110319/1000000)⟩, ⟨359, true, (131761/1000000)⟩, ⟨48, true, (159791/1000000)⟩, ⟨37, true, (10583/62500)⟩, ⟨357, true, (104367/1000000)⟩, ⟨36, true, (152351/1000000)⟩, ⟨268, true, (333283/1000000)⟩, ⟨39, true, (141703/200000)⟩, ⟨35, true, (141703/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 44, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 59, 63, 73, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 7, 89, 47, 88, 14, 70], ⟨169, true, (5129/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 47, 19, 46, 45, 79, 75], ⟨478, true, (100953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 48, 20, 47, 90, 16, 72], ⟨179, true, (48389/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [64, 11, 88, 48, 23, 18, 45], ⟨147, true, (130883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [64, 9, 4, 51, 48, 82, 76], ⟨468, true, (1583/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [65, 80, 22, 50, 55, 48], ⟨357, true, (105087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [65, 43, 95, 96, 35, 34], ⟨26, true, (116757/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [66, 44, 96, 97, 32, 57], ⟨36, true, (19169/125000)⟩⟩]
def state67 : List Endpoint := [⟨36, true, (19169/125000)⟩, ⟨26, true, (116757/1000000)⟩, ⟨357, true, (105087/1000000)⟩, ⟨468, true, (1583/12500)⟩, ⟨147, true, (130883/500000)⟩, ⟨179, true, (48389/200000)⟩, ⟨478, true, (100953/1000000)⟩, ⟨169, true, (5129/40000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [67, 45, 97, 98, 28, 18], ⟨16, true, (112367/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [68, 46, 98, 99, 67, 20], ⟨146, false, (21219/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [68, 51, 1, 100, 95, 8, 40], ⟨678, true, (5333/50000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [33, 13, 11, 98, 102, 95, 27], ⟨236, true, (25377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [66, 8, 25, 94, 80, 32], ⟨47, false, (405967/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [65, 43, 21, 89, 1, 93, 61], ⟨267, true, (2108/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [37, 11, 89, 90, 105, 41, 40], ⟨27, true, (172957/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [38, 12, 90, 91, 39, 64], ⟨37, true, (171417/1000000)⟩⟩]
def state68 : List Endpoint := [⟨37, true, (171417/1000000)⟩, ⟨27, true, (172957/1000000)⟩, ⟨267, true, (2108/15625)⟩, ⟨47, false, (405967/1000000)⟩, ⟨236, true, (25377/200000)⟩, ⟨678, true, (5333/50000)⟩, ⟨146, false, (21219/40000)⟩, ⟨16, true, (112367/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [39, 13, 91, 92, 79, 26, 35], ⟨57, false, (54799/100000)⟩⟩, ⟨.polynomial 42, [104, 23], ⟨35, true, (177307/250000)⟩⟩, ⟨.polynomial 43, [105, 24], ⟨39, true, (177307/250000)⟩⟩, ⟨.polynomial 44, [4, 54, 101], ⟨24, true, (414979/1000000)⟩⟩, ⟨.polynomial 80, [13, 109, 56], ⟨25, true, (453791/1000000)⟩⟩, ⟨.polynomial 81, [14, 12, 101], ⟨12, true, (80531/250000)⟩⟩, ⟨.polynomial 46, [6, 57, 56], ⟨34, true, (431347/1000000)⟩⟩, ⟨.polynomial 47, [15, 14, 54], ⟨13, true, (229427/500000)⟩⟩]
def state69 : List Endpoint := [⟨13, true, (229427/500000)⟩, ⟨34, true, (431347/1000000)⟩, ⟨12, true, (80531/250000)⟩, ⟨25, true, (453791/1000000)⟩, ⟨24, true, (414979/1000000)⟩, ⟨39, true, (177307/250000)⟩, ⟨35, true, (177307/250000)⟩, ⟨57, false, (54799/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 102, [114, 24, 63], ⟨49, true, (512453/1000000)⟩⟩, ⟨.polynomial 50, [114, 112, 29], ⟨57, true, (197523/500000)⟩⟩, ⟨.polynomial 51, [115, 112, 29], ⟨58, true, (125337/250000)⟩⟩, ⟨.polynomial 96, [18, 114, 67], ⟨17, true, (345959/1000000)⟩⟩, ⟨.polynomial 53, [110, 109, 40], ⟨245, true, (205043/500000)⟩⟩, ⟨.polynomial 84, [111, 42, 25], ⟨124, true, (553289/1000000)⟩⟩, ⟨.polynomial 54, [112, 16, 31], ⟨246, true, (377133/1000000)⟩⟩, ⟨.polynomial 55, [17, 110, 20], ⟨268, true, (83643/250000)⟩⟩]
def state70 : List Endpoint := [⟨268, true, (83643/250000)⟩, ⟨246, true, (377133/1000000)⟩, ⟨124, true, (553289/1000000)⟩, ⟨245, true, (205043/500000)⟩, ⟨17, true, (345959/1000000)⟩, ⟨58, true, (125337/250000)⟩, ⟨57, true, (197523/500000)⟩, ⟨49, true, (512453/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨268, true, (83643/250000)⟩, ⟨246, true, (377133/1000000)⟩, ⟨124, true, (553289/1000000)⟩, ⟨245, true, (205043/500000)⟩, ⟨17, true, (345959/1000000)⟩, ⟨58, true, (125337/250000)⟩, ⟨57, true, (197523/500000)⟩, ⟨49, true, (512453/1000000)⟩, ⟨13, true, (229427/500000)⟩, ⟨34, true, (431347/1000000)⟩, ⟨12, true, (80531/250000)⟩, ⟨25, true, (453791/1000000)⟩, ⟨24, true, (414979/1000000)⟩, ⟨39, true, (177307/250000)⟩, ⟨35, true, (177307/250000)⟩, ⟨57, false, (54799/100000)⟩, ⟨37, true, (171417/1000000)⟩, ⟨27, true, (172957/1000000)⟩, ⟨267, true, (2108/15625)⟩, ⟨47, false, (405967/1000000)⟩, ⟨236, true, (25377/200000)⟩, ⟨146, false, (21219/40000)⟩, ⟨357, true, (105087/1000000)⟩, ⟨468, true, (1583/12500)⟩, ⟨147, true, (130883/500000)⟩, ⟨179, true, (48389/200000)⟩, ⟨478, true, (100953/1000000)⟩, ⟨169, true, (5129/40000)⟩, ⟨467, true, (149221/1000000)⟩, ⟨679, true, (105287/500000)⟩, ⟨369, true, (211369/500000)⟩, ⟨367, true, (54689/500000)⟩, ⟨378, true, (133779/1000000)⟩, ⟨345, false, (516451/1000000)⟩, ⟨15, true, (159841/500000)⟩, ⟨127, true, (198523/1000000)⟩, ⟨239, true, (151619/500000)⟩, ⟨59, true, (499/3125)⟩, ⟨45, true, (487353/1000000)⟩, ⟨139, false, (31599/50000)⟩, ⟨178, true, (96997/500000)⟩, ⟨157, true, (143091/500000)⟩, ⟨125, true, (48749/125000)⟩, ⟨347, true, (27727/250000)⟩, ⟨358, true, (10279/62500)⟩, ⟨359, true, (131761/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 30, 31, 33, 34, 37, 38, 40, 41, 42, 45, 48, 51, 53, 55, 62, 64, 65, 66, 70, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 92, [43, 71, 24], ⟨134, true, (232837/500000)⟩⟩, ⟨.polynomial 97, [44, 32, 29], ⟨346, true, (369507/1000000)⟩⟩, ⟨.polynomial 56, [24, 73, 43], ⟨135, true, (484269/1000000)⟩⟩, ⟨.polynomial 57, [74, 35, 43], ⟨138, true, (420773/1000000)⟩⟩, ⟨.polynomial 58, [75, 74, 29], ⟨139, true, (85589/200000)⟩⟩, ⟨.polynomial 59, [17, 89, 16, 90, 59], ⟨26, true, (23419/200000)⟩⟩, ⟨.polynomial 1, [15, 90, 20, 91, 60], ⟨36, true, (153729/1000000)⟩⟩, ⟨.polynomial 85, [0, 44, 20, 91, 65], ⟨69, true, (51629/500000)⟩⟩]
def state71 : List Endpoint := [⟨69, true, (51629/500000)⟩, ⟨36, true, (153729/1000000)⟩, ⟨26, true, (23419/200000)⟩, ⟨139, true, (85589/200000)⟩, ⟨138, true, (420773/1000000)⟩, ⟨135, true, (484269/1000000)⟩, ⟨346, true, (369507/1000000)⟩, ⟨134, true, (232837/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 107, [42, 90, 92, 12, 23], ⟨16, true, (56483/500000)⟩⟩, ⟨.polynomial 61, [23, 79, 25, 54, 64], ⟨357, true, (52747/500000)⟩⟩, ⟨.polynomial 4, [18, 80, 23, 81, 49], ⟨37, true, (17189/100000)⟩⟩, ⟨.polynomial 103, [20, 80, 49, 84, 44], ⟨48, true, (33087/200000)⟩⟩, ⟨.polynomial 63, [26, 81, 50, 56, 64], ⟨345, true, (83349/500000)⟩⟩, ⟨.polynomial 5, [27, 81, 50, 0, 67], ⟨359, true, (16771/125000)⟩⟩, ⟨.polynomial 65, [87, 80, 10, 83, 62], ⟨148, true, (111267/1000000)⟩⟩, ⟨.polynomial 66, [17, 99, 90, 53, 16, 49, 77], ⟨146, true, (78747/250000)⟩⟩]
def state72 : List Endpoint := [⟨146, true, (78747/250000)⟩, ⟨148, true, (111267/1000000)⟩, ⟨359, true, (16771/125000)⟩, ⟨345, true, (83349/500000)⟩, ⟨48, true, (33087/200000)⟩, ⟨37, true, (17189/100000)⟩, ⟨357, true, (52747/500000)⟩, ⟨16, true, (56483/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 67, [91, 22, 34, 50, 51, 100, 78], ⟨167, true, (35627/250000)⟩⟩, ⟨.polynomial 98, [15, 54, 47, 55, 89, 101, 75], ⟨469, true, (1016/3125)⟩⟩, ⟨.polynomial 68, [89, 55, 88, 52, 13, 24, 76], ⟨179, true, (121871/500000)⟩⟩, ⟨.polynomial 88, [6, 99, 88, 8, 92, 25, 38], ⟨358, true, (84031/500000)⟩⟩, ⟨.polynomial 14, [58, 95, 104, 22, 105, 62, 81], ⟨456, true, (38373/125000)⟩⟩, ⟨.polynomial 15, [105, 56, 103, 63, 27, 96, 82], ⟨567, true, (211051/1000000)⟩⟩, ⟨.polynomial 17, [36, 97, 19, 16, 56, 42, 79], ⟨256, true, (61829/250000)⟩⟩, ⟨.polynomial 104, [18, 17, 106, 43, 36, 98, 80], ⟨269, true, (193743/1000000)⟩⟩]
def state73 : List Endpoint := [⟨269, true, (193743/1000000)⟩, ⟨256, true, (61829/250000)⟩, ⟨567, true, (211051/1000000)⟩, ⟨456, true, (38373/125000)⟩, ⟨358, true, (84031/500000)⟩, ⟨179, true, (121871/500000)⟩, ⟨469, true, (1016/3125)⟩, ⟨167, true, (35627/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 70, [10, 41, 61, 103, 37, 100, 82], ⟨279, true, (11867/100000)⟩⟩, ⟨.polynomial 19, [51, 33, 105, 24, 13, 96, 72], ⟨47, true, (38049/250000)⟩⟩, ⟨.polynomial 105, [14, 96, 93, 15, 33, 58, 77], ⟨347, true, (114007/1000000)⟩⟩, ⟨.polynomial 89, [38, 22, 61, 63, 37, 13, 82], ⟨125, true, (9959/25000)⟩⟩, ⟨.polynomial 100, [62, 98, 32, 14, 34, 23, 83], ⟨157, true, (292143/1000000)⟩⟩, ⟨.polynomial 108, [38, 93, 36, 9, 42, 98, 81], ⟨349, true, (219279/1000000)⟩⟩, ⟨.polynomial 22, [116, 57, 66, 21, 43, 105, 89], ⟨136, true, (97413/500000)⟩⟩, ⟨.polynomial 90, [34, 111, 69, 105, 42, 57, 94], ⟨578, true, (23419/125000)⟩⟩]
def state74 : List Endpoint := [⟨578, true, (23419/125000)⟩, ⟨136, true, (97413/500000)⟩, ⟨349, true, (219279/1000000)⟩, ⟨157, true, (292143/1000000)⟩, ⟨125, true, (9959/25000)⟩, ⟨347, true, (114007/1000000)⟩, ⟨47, true, (38049/250000)⟩, ⟨279, true, (11867/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨578, true, (23419/125000)⟩, ⟨136, true, (97413/500000)⟩, ⟨349, true, (219279/1000000)⟩, ⟨157, true, (292143/1000000)⟩, ⟨125, true, (9959/25000)⟩, ⟨347, true, (114007/1000000)⟩, ⟨47, true, (38049/250000)⟩, ⟨279, true, (11867/100000)⟩, ⟨269, true, (193743/1000000)⟩, ⟨256, true, (61829/250000)⟩, ⟨567, true, (211051/1000000)⟩, ⟨456, true, (38373/125000)⟩, ⟨358, true, (84031/500000)⟩, ⟨179, true, (121871/500000)⟩, ⟨469, true, (1016/3125)⟩, ⟨167, true, (35627/250000)⟩, ⟨146, true, (78747/250000)⟩, ⟨148, true, (111267/1000000)⟩, ⟨359, true, (16771/125000)⟩, ⟨48, true, (33087/200000)⟩, ⟨37, true, (17189/100000)⟩, ⟨357, true, (52747/500000)⟩, ⟨16, true, (56483/500000)⟩, ⟨69, true, (51629/500000)⟩, ⟨36, true, (153729/1000000)⟩, ⟨26, true, (23419/200000)⟩, ⟨135, true, (484269/1000000)⟩, ⟨268, true, (83643/250000)⟩, ⟨246, true, (377133/1000000)⟩, ⟨58, true, (125337/250000)⟩, ⟨13, true, (229427/500000)⟩, ⟨39, true, (177307/250000)⟩, ⟨35, true, (177307/250000)⟩, ⟨57, false, (54799/100000)⟩, ⟨27, true, (172957/1000000)⟩, ⟨146, false, (21219/40000)⟩, ⟨468, true, (1583/12500)⟩, ⟨147, true, (130883/500000)⟩, ⟨679, true, (105287/500000)⟩, ⟨378, true, (133779/1000000)⟩, ⟨15, true, (159841/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 32, 33, 37, 40, 45, 46, 47, 49, 53, 55, 56, 61, 64, 66, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 71, [26, 72, 40, 39, 30, 0, 52], ⟨178, true, (12391/62500)⟩⟩, ⟨.polynomial 72, [35, 7, 70], ⟨24, true, (418153/1000000)⟩⟩, ⟨.polynomial 24, [27, 78, 11], ⟨25, true, (457411/1000000)⟩⟩, ⟨.polynomial 73, [28, 25, 70], ⟨12, true, (323061/1000000)⟩⟩, ⟨.polynomial 106, [29, 27, 12], ⟨29, true, (25881/62500)⟩⟩, ⟨.polynomial 26, [25, 11, 10], ⟨34, true, (438093/1000000)⟩⟩, ⟨.polynomial 74, [30, 28, 7], ⟨13, true, (461521/1000000)⟩⟩, ⟨.polynomial 75, [0, 56, 48], ⟨139, false, (626809/1000000)⟩⟩]
def state75 : List Endpoint := [⟨139, false, (626809/1000000)⟩, ⟨13, true, (461521/1000000)⟩, ⟨34, true, (438093/1000000)⟩, ⟨29, true, (25881/62500)⟩, ⟨12, true, (323061/1000000)⟩, ⟨25, true, (457411/1000000)⟩, ⟨24, true, (418153/1000000)⟩, ⟨178, true, (12391/62500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 27, [28, 80, 47], ⟨38, true, (398669/1000000)⟩⟩, ⟨.polynomial 28, [29, 58, 72], ⟨79, false, (14361/25000)⟩⟩, ⟨.polynomial 29, [87, 86, 21], ⟨45, true, (61623/125000)⟩⟩, ⟨.polynomial 30, [88, 33, 27], ⟨14, true, (260477/500000)⟩⟩, ⟨.polynomial 76, [52, 53, 70], ⟨59, true, (81841/500000)⟩⟩, ⟨.polynomial 31, [89, 87, 23], ⟨57, true, (397051/1000000)⟩⟩, ⟨.polynomial 77, [36, 88, 29], ⟨17, true, (174237/500000)⟩⟩, ⟨.polynomial 33, [89, 38, 53], ⟨79, true, (25427/62500)⟩⟩]
def state76 : List Endpoint := [⟨79, true, (25427/62500)⟩, ⟨17, true, (174237/500000)⟩, ⟨57, true, (397051/1000000)⟩, ⟨59, true, (81841/500000)⟩, ⟨14, true, (260477/500000)⟩, ⟨45, true, (61623/125000)⟩, ⟨79, false, (14361/25000)⟩, ⟨38, true, (398669/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [87, 84, 37], ⟨235, true, (145747/500000)⟩⟩, ⟨.polynomial 34, [88, 24, 80], ⟨239, true, (30467/100000)⟩⟩, ⟨.polynomial 36, [86, 84, 18], ⟨258, true, (46669/125000)⟩⟩, ⟨.polynomial 94, [24, 83, 56], ⟨134, true, (468773/1000000)⟩⟩, ⟨.polynomial 79, [41, 84, 23], ⟨135, true, (490637/1000000)⟩⟩, ⟨.polynomial 37, [85, 84, 34], ⟨139, true, (214871/500000)⟩⟩, ⟨.polynomial 38, [7, 77], ⟨127, true, (100419/500000)⟩⟩, ⟨.polynomial 95, [12, 56], ⟨457, true, (228907/1000000)⟩⟩]
def state77 : List Endpoint := [⟨457, true, (228907/1000000)⟩, ⟨127, true, (100419/500000)⟩, ⟨139, true, (214871/500000)⟩, ⟨135, true, (490637/1000000)⟩, ⟨134, true, (468773/1000000)⟩, ⟨258, true, (46669/125000)⟩, ⟨239, true, (30467/100000)⟩, ⟨235, true, (145747/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 91, [35, 59], ⟨145, true, (147797/1000000)⟩⟩, ⟨.polynomial 39, [21], ⟨15, true, (323061/1000000)⟩⟩, ⟨.polynomial 101, [5], ⟨345, false, (509363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [84, 96, 33, 61, 18, 97, 92], ⟨378, true, (67099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [83, 95, 50, 53, 60, 11, 7], ⟨356, true, (217467/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [84, 96, 51, 54, 49, 100, 93], ⟨367, true, (13741/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [85, 97, 52, 55, 61, 12, 8], ⟨369, true, (42527/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [86, 98, 53, 56, 17, 99, 34], ⟨567, true, (106023/500000)⟩⟩]
def state78 : List Endpoint := [⟨567, true, (106023/500000)⟩, ⟨369, true, (42527/100000)⟩, ⟨367, true, (13741/125000)⟩, ⟨356, true, (217467/500000)⟩, ⟨378, true, (67099/500000)⟩, ⟨345, false, (509363/1000000)⟩, ⟨15, true, (323061/1000000)⟩, ⟨145, true, (147797/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [87, 99, 54, 57, 61, 13, 91], ⟨568, true, (317413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [88, 100, 55, 58, 17, 40, 46], ⟨679, true, (107147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [88, 100, 106, 68, 111, 62, 70], ⟨467, true, (150323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [87, 6, 111, 59, 66, 22], ⟨69, true, (2599/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 7, 112, 60, 111, 14, 94], ⟨169, true, (128729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [89, 58, 23, 57, 56, 102, 99], ⟨478, true, (50859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 59, 24, 58, 113, 16, 96], ⟨179, true, (245543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [89, 11, 111, 59, 27, 19, 56], ⟨147, true, (265573/1000000)⟩⟩]
def state79 : List Endpoint := [⟨147, true, (265573/1000000)⟩, ⟨179, true, (245543/1000000)⟩, ⟨478, true, (50859/500000)⟩, ⟨169, true, (128729/1000000)⟩, ⟨69, true, (2599/25000)⟩, ⟨467, true, (150323/1000000)⟩, ⟨679, true, (107147/500000)⟩, ⟨568, true, (317413/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [89, 9, 4, 64, 59, 105, 100], ⟨468, true, (129701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [90, 104, 25, 61, 73, 59], ⟨357, true, (106061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [90, 53, 118, 119, 40, 39], ⟨26, true, (11801/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [91, 54, 119, 120, 37, 75], ⟨36, true, (77319/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [92, 55, 120, 121, 32, 18], ⟨16, true, (56879/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [92, 61, 0, 122, 117, 7, 44], ⟨678, true, (107317/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [79, 14, 120, 122, 20, 31], ⟨16, true, (56983/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [37, 13, 11, 121, 125, 118, 29], ⟨236, true, (31817/250000)⟩⟩]
def state80 : List Endpoint := [⟨236, true, (31817/250000)⟩, ⟨16, true, (56983/500000)⟩, ⟨678, true, (107317/1000000)⟩, ⟨16, true, (56879/500000)⟩, ⟨36, true, (77319/500000)⟩, ⟨26, true, (11801/100000)⟩, ⟨357, true, (106061/1000000)⟩, ⟨468, true, (129701/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨236, true, (31817/250000)⟩, ⟨16, true, (56983/500000)⟩, ⟨678, true, (107317/1000000)⟩, ⟨36, true, (77319/500000)⟩, ⟨26, true, (11801/100000)⟩, ⟨357, true, (106061/1000000)⟩, ⟨468, true, (129701/1000000)⟩, ⟨147, true, (265573/1000000)⟩, ⟨179, true, (245543/1000000)⟩, ⟨478, true, (50859/500000)⟩, ⟨169, true, (128729/1000000)⟩, ⟨69, true, (2599/25000)⟩, ⟨467, true, (150323/1000000)⟩, ⟨679, true, (107147/500000)⟩, ⟨568, true, (317413/1000000)⟩, ⟨567, true, (106023/500000)⟩, ⟨369, true, (42527/100000)⟩, ⟨367, true, (13741/125000)⟩, ⟨378, true, (67099/500000)⟩, ⟨345, false, (509363/1000000)⟩, ⟨15, true, (323061/1000000)⟩, ⟨145, true, (147797/1000000)⟩, ⟨457, true, (228907/1000000)⟩, ⟨127, true, (100419/500000)⟩, ⟨239, true, (30467/100000)⟩, ⟨59, true, (81841/500000)⟩, ⟨14, true, (260477/500000)⟩, ⟨45, true, (61623/125000)⟩, ⟨139, false, (626809/1000000)⟩, ⟨13, true, (461521/1000000)⟩, ⟨29, true, (25881/62500)⟩, ⟨12, true, (323061/1000000)⟩, ⟨178, true, (12391/62500)⟩, ⟨136, true, (97413/500000)⟩, ⟨349, true, (219279/1000000)⟩, ⟨157, true, (292143/1000000)⟩, ⟨125, true, (9959/25000)⟩, ⟨347, true, (114007/1000000)⟩, ⟨47, true, (38049/250000)⟩, ⟨256, true, (61829/250000)⟩, ⟨358, true, (84031/500000)⟩, ⟨469, true, (1016/3125)⟩, ⟨359, true, (16771/125000)⟩, ⟨268, true, (83643/250000)⟩, ⟨39, true, (177307/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 30, 35, 36, 37, 40, 41, 43, 44, 47, 49, 50, 51, 52, 53, 54, 57, 60, 62, 66, 75, 79, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [48, 22, 70, 71, 31, 26, 20], ⟨17, true, (349733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, false⟩, [48, 8, 24, 72, 61, 27], ⟨47, false, (25213/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [48, 34, 20, 68, 2, 71, 45], ⟨267, true, (27081/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [31, 11, 68, 69, 83, 34, 33], ⟨27, true, (6991/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [32, 12, 69, 70, 33, 48], ⟨37, true, (21713/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [33, 13, 70, 71, 60, 25, 30], ⟨57, false, (68023/125000)⟩⟩, ⟨.polynomial 42, [82, 23], ⟨35, true, (354889/500000)⟩⟩, ⟨.polynomial 43, [83, 24], ⟨39, true, (354889/500000)⟩⟩]
def state81 : List Endpoint := [⟨39, true, (354889/500000)⟩, ⟨35, true, (354889/500000)⟩, ⟨57, false, (68023/125000)⟩, ⟨37, true, (21713/125000)⟩, ⟨27, true, (6991/40000)⟩, ⟨267, true, (27081/200000)⟩, ⟨47, false, (25213/62500)⟩, ⟨17, true, (349733/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 44, [4, 46, 79], ⟨24, true, (419971/1000000)⟩⟩, ⟨.polynomial 80, [13, 87, 48], ⟨25, true, (229163/500000)⟩⟩, ⟨.polynomial 81, [14, 11, 79], ⟨12, true, (20311/62500)⟩⟩, ⟨.polynomial 46, [6, 49, 48], ⟨34, true, (439907/1000000)⟩⟩, ⟨.polynomial 47, [15, 13, 45], ⟨13, true, (46343/100000)⟩⟩, ⟨.polynomial 102, [92, 24, 54], ⟨49, true, (3263/6250)⟩⟩, ⟨.polynomial 50, [92, 90, 29], ⟨57, true, (199023/500000)⟩⟩, ⟨.polynomial 51, [93, 90, 29], ⟨58, true, (503413/1000000)⟩⟩]
def state82 : List Endpoint := [⟨58, true, (503413/1000000)⟩, ⟨57, true, (199023/500000)⟩, ⟨49, true, (3263/6250)⟩, ⟨13, true, (46343/100000)⟩, ⟨34, true, (439907/1000000)⟩, ⟨12, true, (20311/62500)⟩, ⟨25, true, (229163/500000)⟩, ⟨24, true, (419971/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 53, [87, 86, 38], ⟨245, true, (414907/1000000)⟩⟩, ⟨.polynomial 84, [88, 40, 24], ⟨124, true, (559411/1000000)⟩⟩, ⟨.polynomial 54, [89, 15, 30], ⟨246, true, (47341/125000)⟩⟩, ⟨.polynomial 55, [16, 87, 21], ⟨268, true, (167861/500000)⟩⟩, ⟨.polynomial 92, [57, 86, 27], ⟨134, true, (23629/50000)⟩⟩, ⟨.polynomial 97, [58, 38, 33], ⟨346, true, (187129/500000)⟩⟩, ⟨.polynomial 56, [27, 88, 57], ⟨135, true, (122801/250000)⟩⟩, ⟨.polynomial 58, [89, 88, 31], ⟨139, true, (431543/1000000)⟩⟩]
def state83 : List Endpoint := [⟨139, true, (431543/1000000)⟩, ⟨135, true, (122801/250000)⟩, ⟨346, true, (187129/500000)⟩, ⟨134, true, (23629/50000)⟩, ⟨268, true, (167861/500000)⟩, ⟨246, true, (47341/125000)⟩, ⟨124, true, (559411/1000000)⟩, ⟨245, true, (414907/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 59, [15, 102, 14, 103, 75], ⟨26, true, (118379/1000000)⟩⟩, ⟨.polynomial 1, [13, 103, 18, 104, 76], ⟨36, true, (154957/1000000)⟩⟩, ⟨.polynomial 85, [0, 51, 18, 104, 81], ⟨69, true, (13031/125000)⟩⟩, ⟨.polynomial 107, [47, 103, 105, 26, 21], ⟨16, true, (114979/1000000)⟩⟩, ⟨.polynomial 61, [21, 93, 23, 70, 80], ⟨357, true, (26603/250000)⟩⟩, ⟨.polynomial 4, [16, 94, 21, 95, 57], ⟨37, true, (174069/1000000)⟩⟩, ⟨.polynomial 103, [18, 94, 57, 97, 49], ⟨48, true, (21291/125000)⟩⟩, ⟨.polynomial 109, [0, 94, 17, 95, 82], ⟨489, true, (23331/250000)⟩⟩]
def state84 : List Endpoint := [⟨489, true, (23331/250000)⟩, ⟨48, true, (21291/125000)⟩, ⟨37, true, (174069/1000000)⟩, ⟨357, true, (26603/250000)⟩, ⟨16, true, (114979/1000000)⟩, ⟨69, true, (13031/125000)⟩, ⟨36, true, (154957/1000000)⟩, ⟨26, true, (118379/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 110, [11, 96, 99, 53, 51], ⟨148, true, (113269/1000000)⟩⟩, ⟨.polynomial 111, [23, 96, 58, 16, 84], ⟨259, true, (80099/500000)⟩⟩, ⟨.polynomial 63, [27, 98, 61, 74, 84], ⟨345, true, (169837/1000000)⟩⟩, ⟨.polynomial 5, [28, 98, 60, 0, 86], ⟨359, true, (67977/500000)⟩⟩, ⟨.polynomial 66, [18, 114, 105, 63, 17, 56, 95], ⟨146, true, (159583/500000)⟩⟩, ⟨.polynomial 67, [106, 22, 34, 57, 60, 115, 96], ⟨167, true, (36029/250000)⟩⟩, ⟨.polynomial 98, [16, 63, 54, 65, 72, 116, 93], ⟨469, true, (6647/20000)⟩⟩, ⟨.polynomial 68, [105, 64, 104, 59, 15, 24, 94], ⟨179, true, (30953/125000)⟩⟩]
def state85 : List Endpoint := [⟨179, true, (30953/125000)⟩, ⟨469, true, (6647/20000)⟩, ⟨167, true, (36029/250000)⟩, ⟨146, true, (159583/500000)⟩, ⟨359, true, (67977/500000)⟩, ⟨345, true, (169837/1000000)⟩, ⟨259, true, (80099/500000)⟩, ⟨148, true, (113269/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨179, true, (30953/125000)⟩, ⟨469, true, (6647/20000)⟩, ⟨167, true, (36029/250000)⟩, ⟨146, true, (159583/500000)⟩, ⟨359, true, (67977/500000)⟩, ⟨345, true, (169837/1000000)⟩, ⟨259, true, (80099/500000)⟩, ⟨148, true, (113269/1000000)⟩, ⟨489, true, (23331/250000)⟩, ⟨48, true, (21291/125000)⟩, ⟨37, true, (174069/1000000)⟩, ⟨357, true, (26603/250000)⟩, ⟨16, true, (114979/1000000)⟩, ⟨69, true, (13031/125000)⟩, ⟨36, true, (154957/1000000)⟩, ⟨26, true, (118379/1000000)⟩, ⟨139, true, (431543/1000000)⟩, ⟨135, true, (122801/250000)⟩, ⟨134, true, (23629/50000)⟩, ⟨268, true, (167861/500000)⟩, ⟨246, true, (47341/125000)⟩, ⟨124, true, (559411/1000000)⟩, ⟨245, true, (414907/1000000)⟩, ⟨58, true, (503413/1000000)⟩, ⟨57, true, (199023/500000)⟩, ⟨49, true, (3263/6250)⟩, ⟨13, true, (46343/100000)⟩, ⟨12, true, (20311/62500)⟩, ⟨25, true, (229163/500000)⟩, ⟨39, true, (354889/500000)⟩, ⟨35, true, (354889/500000)⟩, ⟨57, false, (68023/125000)⟩, ⟨27, true, (6991/40000)⟩, ⟨47, false, (25213/62500)⟩, ⟨17, true, (349733/1000000)⟩, ⟨236, true, (31817/250000)⟩, ⟨468, true, (129701/1000000)⟩, ⟨147, true, (265573/1000000)⟩, ⟨478, true, (50859/500000)⟩, ⟨169, true, (128729/1000000)⟩, ⟨679, true, (107147/500000)⟩, ⟨378, true, (67099/500000)⟩, ⟨345, false, (509363/1000000)⟩, ⟨15, true, (323061/1000000)⟩, ⟨127, true, (100419/500000)⟩, ⟨239, true, (30467/100000)⟩, ⟨59, true, (81841/500000)⟩, ⟨45, true, (61623/125000)⟩, ⟨125, true, (9959/25000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 36, 38, 39, 40, 46, 47, 49, 50, 53, 58, 59, 60, 63, 64, 65, 67, 76, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 88, [5, 77, 67, 10, 70, 24, 33], ⟨358, true, (85523/500000)⟩⟩, ⟨.polynomial 14, [48, 73, 82, 22, 83, 49, 62], ⟨456, true, (311301/1000000)⟩⟩, ⟨.polynomial 15, [83, 46, 81, 50, 26, 74, 63], ⟨567, true, (213987/1000000)⟩⟩, ⟨.polynomial 17, [33, 75, 20, 18, 46, 38, 60], ⟨256, true, (250417/1000000)⟩⟩, ⟨.polynomial 104, [20, 19, 84, 39, 33, 76, 61], ⟨269, true, (24419/125000)⟩⟩, ⟨.polynomial 70, [9, 37, 51, 81, 34, 78, 63], ⟨279, true, (119787/1000000)⟩⟩, ⟨.polynomial 19, [44, 32, 83, 24, 15, 75, 56], ⟨47, true, (15497/100000)⟩⟩, ⟨.polynomial 105, [16, 75, 15, 17, 32, 48, 59], ⟨347, true, (5827/50000)⟩⟩]
def state86 : List Endpoint := [⟨347, true, (5827/50000)⟩, ⟨47, true, (15497/100000)⟩, ⟨279, true, (119787/1000000)⟩, ⟨269, true, (24419/125000)⟩, ⟨256, true, (250417/1000000)⟩, ⟨567, true, (213987/1000000)⟩, ⟨456, true, (311301/1000000)⟩, ⟨358, true, (85523/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 89, [36, 24, 51, 53, 35, 12, 63], ⟨125, true, (405557/1000000)⟩⟩, ⟨.polynomial 100, [52, 77, 43, 13, 33, 25, 64], ⟨157, true, (297101/1000000)⟩⟩, ⟨.polynomial 112, [36, 76, 26, 57, 59, 52, 65], ⟨145, true, (153707/1000000)⟩⟩, ⟨.polynomial 22, [94, 50, 56, 23, 40, 83, 70], ⟨136, true, (196343/1000000)⟩⟩, ⟨.polynomial 90, [34, 89, 59, 83, 40, 50, 75], ⟨578, true, (189933/1000000)⟩⟩, ⟨.polynomial 71, [30, 90, 56, 54, 39, 0, 71], ⟨178, true, (40401/200000)⟩⟩, ⟨.polynomial 72, [46, 7, 88], ⟨24, true, (84549/200000)⟩⟩, ⟨.polynomial 24, [30, 96, 11], ⟨25, true, (115449/250000)⟩⟩]
def state87 : List Endpoint := [⟨25, true, (115449/250000)⟩, ⟨24, true, (84549/200000)⟩, ⟨178, true, (40401/200000)⟩, ⟨578, true, (189933/1000000)⟩, ⟨136, true, (196343/1000000)⟩, ⟨145, true, (153707/1000000)⟩, ⟨157, true, (297101/1000000)⟩, ⟨125, true, (405557/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 73, [31, 28, 88], ⟨12, true, (163179/500000)⟩⟩, ⟨.polynomial 106, [32, 30, 12], ⟨29, true, (417979/1000000)⟩⟩, ⟨.polynomial 26, [28, 11, 10], ⟨34, true, (445579/1000000)⟩⟩, ⟨.polynomial 74, [33, 31, 7], ⟨13, true, (466279/1000000)⟩⟩, ⟨.polynomial 75, [75, 69, 36], ⟨13, false, (656787/1000000)⟩⟩, ⟨.polynomial 75, [1, 76, 70], ⟨139, false, (622051/1000000)⟩⟩, ⟨.polynomial 27, [32, 99, 63], ⟨38, true, (401267/1000000)⟩⟩, ⟨.polynomial 28, [33, 78, 91], ⟨79, false, (572261/1000000)⟩⟩]
def state88 : List Endpoint := [⟨79, false, (572261/1000000)⟩, ⟨38, true, (401267/1000000)⟩, ⟨139, false, (622051/1000000)⟩, ⟨13, false, (656787/1000000)⟩, ⟨13, true, (466279/1000000)⟩, ⟨34, true, (445579/1000000)⟩, ⟨29, true, (417979/1000000)⟩, ⟨12, true, (163179/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 29, [106, 105, 22], ⟨45, true, (497301/1000000)⟩⟩, ⟨.polynomial 30, [107, 37, 28], ⟨14, true, (105429/200000)⟩⟩, ⟨.polynomial 76, [69, 75, 90], ⟨59, true, (167061/1000000)⟩⟩, ⟨.polynomial 31, [108, 106, 24], ⟨57, true, (399987/1000000)⟩⟩, ⟨.polynomial 77, [40, 107, 30], ⟨17, true, (70419/200000)⟩⟩, ⟨.polynomial 33, [108, 42, 69], ⟨79, true, (205771/500000)⟩⟩, ⟨.polynomial 78, [106, 103, 41], ⟨235, true, (73103/250000)⟩⟩, ⟨.polynomial 34, [107, 25, 99], ⟨239, true, (305787/1000000)⟩⟩]
def state89 : List Endpoint := [⟨239, true, (305787/1000000)⟩, ⟨235, true, (73103/250000)⟩, ⟨79, true, (205771/500000)⟩, ⟨17, true, (70419/200000)⟩, ⟨57, true, (399987/1000000)⟩, ⟨59, true, (167061/1000000)⟩, ⟨14, true, (105429/200000)⟩, ⟨45, true, (497301/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 36, [105, 103, 19], ⟨258, true, (375933/1000000)⟩⟩, ⟨.polynomial 94, [25, 102, 70], ⟨134, true, (475113/1000000)⟩⟩, ⟨.polynomial 79, [45, 103, 24], ⟨135, true, (496513/1000000)⟩⟩, ⟨.polynomial 37, [104, 103, 35], ⟨139, true, (54203/125000)⟩⟩, ⟨.polynomial 38, [7, 97], ⟨127, true, (8117/40000)⟩⟩, ⟨.polynomial 95, [12, 68], ⟨457, true, (116381/500000)⟩⟩, ⟨.polynomial 39, [21], ⟨15, true, (163179/500000)⟩⟩, ⟨.polynomial 101, [4], ⟨345, false, (503487/1000000)⟩⟩]
def state90 : List Endpoint := [⟨345, false, (503487/1000000)⟩, ⟨15, true, (163179/500000)⟩, ⟨457, true, (116381/500000)⟩, ⟨127, true, (8117/40000)⟩, ⟨139, true, (54203/125000)⟩, ⟨135, true, (496513/1000000)⟩, ⟨134, true, (475113/1000000)⟩, ⟨258, true, (375933/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨345, false, (503487/1000000)⟩, ⟨15, true, (163179/500000)⟩, ⟨457, true, (116381/500000)⟩, ⟨127, true, (8117/40000)⟩, ⟨139, true, (54203/125000)⟩, ⟨135, true, (496513/1000000)⟩, ⟨134, true, (475113/1000000)⟩, ⟨258, true, (375933/1000000)⟩, ⟨239, true, (305787/1000000)⟩, ⟨235, true, (73103/250000)⟩, ⟨79, true, (205771/500000)⟩, ⟨17, true, (70419/200000)⟩, ⟨57, true, (399987/1000000)⟩, ⟨59, true, (167061/1000000)⟩, ⟨14, true, (105429/200000)⟩, ⟨45, true, (497301/1000000)⟩, ⟨79, false, (572261/1000000)⟩, ⟨38, true, (401267/1000000)⟩, ⟨139, false, (622051/1000000)⟩, ⟨13, false, (656787/1000000)⟩, ⟨13, true, (466279/1000000)⟩, ⟨34, true, (445579/1000000)⟩, ⟨29, true, (417979/1000000)⟩, ⟨12, true, (163179/500000)⟩, ⟨25, true, (115449/250000)⟩, ⟨24, true, (84549/200000)⟩, ⟨178, true, (40401/200000)⟩, ⟨136, true, (196343/1000000)⟩, ⟨145, true, (153707/1000000)⟩, ⟨157, true, (297101/1000000)⟩, ⟨125, true, (405557/1000000)⟩, ⟨347, true, (5827/50000)⟩, ⟨47, true, (15497/100000)⟩, ⟨279, true, (119787/1000000)⟩, ⟨256, true, (250417/1000000)⟩, ⟨456, true, (311301/1000000)⟩, ⟨358, true, (85523/500000)⟩, ⟨179, true, (30953/125000)⟩, ⟨469, true, (6647/20000)⟩, ⟨359, true, (67977/500000)⟩, ⟨259, true, (80099/500000)⟩, ⟨148, true, (113269/1000000)⟩, ⟨489, true, (23331/250000)⟩, ⟨48, true, (21291/125000)⟩, ⟨37, true, (174069/1000000)⟩, ⟨357, true, (26603/250000)⟩, ⟨16, true, (114979/1000000)⟩, ⟨36, true, (154957/1000000)⟩, ⟨26, true, (118379/1000000)⟩, ⟨268, true, (167861/500000)⟩, ⟨246, true, (47341/125000)⟩, ⟨58, true, (503413/1000000)⟩, ⟨39, true, (354889/500000)⟩, ⟨35, true, (354889/500000)⟩, ⟨57, false, (68023/125000)⟩, ⟨27, true, (6991/40000)⟩, ⟨468, true, (129701/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 59, 60, 63, 69, 70, 71, 72, 76, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [70, 81, 32, 55, 17, 82, 77], ⟨378, true, (134549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [71, 82, 33, 56, 14, 41, 74], ⟨579, true, (59037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [70, 81, 48, 50, 55, 11, 7], ⟨356, true, (437717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [71, 82, 49, 51, 47, 86, 79], ⟨367, true, (22079/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [72, 83, 50, 52, 56, 12, 8], ⟨369, true, (6678/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [73, 84, 51, 53, 17, 85, 34], ⟨567, true, (10731/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [74, 85, 52, 54, 57, 13, 78], ⟨568, true, (319279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [75, 86, 53, 55, 17, 40, 44], ⟨679, true, (54327/250000)⟩⟩]
def state91 : List Endpoint := [⟨679, true, (54327/250000)⟩, ⟨568, true, (319279/1000000)⟩, ⟨567, true, (10731/50000)⟩, ⟨369, true, (6678/15625)⟩, ⟨367, true, (22079/200000)⟩, ⟨356, true, (437717/1000000)⟩, ⟨579, true, (59037/500000)⟩, ⟨378, true, (134549/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [75, 86, 92, 63, 97, 58, 64], ⟨467, true, (151647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [74, 6, 97, 56, 61, 22], ⟨69, true, (20969/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 7, 98, 57, 97, 14, 81], ⟨169, true, (129141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 56, 23, 55, 54, 88, 85], ⟨478, true, (25597/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 57, 24, 56, 99, 16, 83], ⟨179, true, (248443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [77, 12, 97, 57, 27, 19, 54], ⟨147, true, (134759/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [77, 9, 4, 61, 57, 91, 56], ⟨468, true, (26487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [78, 90, 25, 59, 68, 54], ⟨357, true, (2671/25000)⟩⟩]
def state92 : List Endpoint := [⟨357, true, (2671/25000)⟩, ⟨468, true, (26487/200000)⟩, ⟨147, true, (134759/500000)⟩, ⟨179, true, (248443/1000000)⟩, ⟨478, true, (25597/250000)⟩, ⟨169, true, (129141/1000000)⟩, ⟨69, true, (20969/200000)⟩, ⟨467, true, (151647/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [78, 51, 104, 105, 41, 40], ⟨26, true, (5961/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [79, 52, 105, 106, 38, 70], ⟨36, true, (77861/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [72, 12, 104, 106, 19, 29], ⟨16, true, (57973/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [35, 11, 9, 105, 109, 102, 27], ⟨236, true, (6379/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [79, 22, 100, 101, 43, 34, 21], ⟨17, true, (17671/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [79, 47, 20, 97, 1, 100, 70], ⟨267, true, (67919/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [40, 9, 97, 98, 112, 45, 44], ⟨27, true, (88237/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [41, 10, 98, 99, 43, 75], ⟨37, true, (87913/500000)⟩⟩]
def state93 : List Endpoint := [⟨37, true, (87913/500000)⟩, ⟨27, true, (88237/500000)⟩, ⟨267, true, (67919/500000)⟩, ⟨17, true, (17671/50000)⟩, ⟨236, true, (6379/50000)⟩, ⟨16, true, (57973/500000)⟩, ⟨36, true, (77861/500000)⟩, ⟨26, true, (5961/50000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨37, true, (87913/500000)⟩, ⟨27, true, (88237/500000)⟩, ⟨267, true, (67919/500000)⟩, ⟨17, true, (17671/50000)⟩, ⟨236, true, (6379/50000)⟩, ⟨16, true, (57973/500000)⟩, ⟨36, true, (77861/500000)⟩, ⟨26, true, (5961/50000)⟩, ⟨357, true, (2671/25000)⟩, ⟨468, true, (26487/200000)⟩, ⟨147, true, (134759/500000)⟩, ⟨179, true, (248443/1000000)⟩, ⟨478, true, (25597/250000)⟩, ⟨169, true, (129141/1000000)⟩, ⟨69, true, (20969/200000)⟩, ⟨467, true, (151647/1000000)⟩, ⟨679, true, (54327/250000)⟩, ⟨568, true, (319279/1000000)⟩, ⟨567, true, (10731/50000)⟩, ⟨367, true, (22079/200000)⟩, ⟨579, true, (59037/500000)⟩, ⟨378, true, (134549/1000000)⟩, ⟨345, false, (503487/1000000)⟩, ⟨15, true, (163179/500000)⟩, ⟨457, true, (116381/500000)⟩, ⟨127, true, (8117/40000)⟩, ⟨239, true, (305787/1000000)⟩, ⟨59, true, (167061/1000000)⟩, ⟨45, true, (497301/1000000)⟩, ⟨139, false, (622051/1000000)⟩, ⟨13, false, (656787/1000000)⟩, ⟨136, true, (196343/1000000)⟩, ⟨145, true, (153707/1000000)⟩, ⟨157, true, (297101/1000000)⟩, ⟨125, true, (405557/1000000)⟩, ⟨347, true, (5827/50000)⟩, ⟨47, true, (15497/100000)⟩, ⟨256, true, (250417/1000000)⟩, ⟨358, true, (85523/500000)⟩, ⟨469, true, (6647/20000)⟩, ⟨359, true, (67977/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 32, 37, 39, 42, 43, 51, 52, 53, 54, 55, 56, 58, 60, 62, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [29, 11, 59, 60, 49, 23, 27], ⟨57, false, (135161/250000)⟩⟩, ⟨.polynomial 42, [71, 20], ⟨35, true, (142049/200000)⟩⟩, ⟨.polynomial 43, [72, 21], ⟨39, true, (142049/200000)⟩⟩, ⟨.polynomial 44, [4, 39, 68], ⟨24, true, (106111/250000)⟩⟩, ⟨.polynomial 80, [11, 76, 41], ⟨25, true, (462637/1000000)⟩⟩, ⟨.polynomial 81, [12, 10, 68], ⟨12, true, (164083/500000)⟩⟩, ⟨.polynomial 46, [6, 42, 41], ⟨34, true, (55917/125000)⟩⟩, ⟨.polynomial 47, [13, 12, 38], ⟨13, true, (468011/1000000)⟩⟩]
def state94 : List Endpoint := [⟨13, true, (468011/1000000)⟩, ⟨34, true, (55917/125000)⟩, ⟨12, true, (164083/500000)⟩, ⟨25, true, (462637/1000000)⟩, ⟨24, true, (106111/250000)⟩, ⟨39, true, (142049/200000)⟩, ⟨35, true, (142049/200000)⟩, ⟨57, false, (135161/250000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 102, [81, 22, 47], ⟨49, true, (106039/200000)⟩⟩, ⟨.polynomial 50, [81, 79, 27], ⟨57, true, (20031/50000)⟩⟩, ⟨.polynomial 51, [82, 79, 27], ⟨58, true, (505279/1000000)⟩⟩, ⟨.polynomial 53, [76, 75, 35], ⟨245, true, (209381/500000)⟩⟩, ⟨.polynomial 84, [77, 37, 22], ⟨124, true, (565443/1000000)⟩⟩, ⟨.polynomial 54, [78, 15, 28], ⟨246, true, (76097/200000)⟩⟩, ⟨.polynomial 92, [49, 74, 24], ⟨134, true, (239529/500000)⟩⟩, ⟨.polynomial 56, [23, 75, 48], ⟨135, true, (496941/1000000)⟩⟩]
def state95 : List Endpoint := [⟨135, true, (496941/1000000)⟩, ⟨134, true, (239529/500000)⟩, ⟨246, true, (76097/200000)⟩, ⟨124, true, (565443/1000000)⟩, ⟨245, true, (209381/500000)⟩, ⟨58, true, (505279/1000000)⟩, ⟨57, true, (20031/50000)⟩, ⟨49, true, (106039/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 58, [76, 75, 27], ⟨139, true, (434443/1000000)⟩⟩, ⟨.polynomial 59, [13, 89, 12, 90, 63], ⟨26, true, (119563/1000000)⟩⟩, ⟨.polynomial 1, [11, 90, 16, 91, 64], ⟨36, true, (156021/1000000)⟩⟩, ⟨.polynomial 85, [0, 46, 16, 91, 68], ⟨69, true, (52549/500000)⟩⟩, ⟨.polynomial 107, [43, 90, 92, 23, 19], ⟨16, true, (116933/1000000)⟩⟩, ⟨.polynomial 61, [19, 80, 21, 61, 68], ⟨357, true, (107177/1000000)⟩⟩, ⟨.polynomial 4, [14, 81, 19, 82, 51], ⟨37, true, (35231/200000)⟩⟩, ⟨.polynomial 103, [16, 81, 51, 84, 45], ⟨48, true, (34897/200000)⟩⟩]
def state96 : List Endpoint := [⟨48, true, (34897/200000)⟩, ⟨37, true, (35231/200000)⟩, ⟨357, true, (107177/1000000)⟩, ⟨16, true, (116933/1000000)⟩, ⟨69, true, (52549/500000)⟩, ⟨36, true, (156021/1000000)⟩, ⟨26, true, (119563/1000000)⟩, ⟨139, true, (434443/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 109, [0, 81, 15, 82, 70], ⟨489, true, (47489/500000)⟩⟩, ⟨.polynomial 110, [10, 83, 86, 57, 47], ⟨148, true, (116879/1000000)⟩⟩, ⟨.polynomial 111, [21, 83, 53, 14, 72], ⟨259, true, (5117/31250)⟩⟩, ⟨.polynomial 63, [25, 85, 55, 65, 72], ⟨345, true, (172407/1000000)⟩⟩, ⟨.polynomial 5, [26, 85, 55, 0, 74], ⟨359, true, (137471/1000000)⟩⟩, ⟨.polynomial 8, [93, 26, 49, 103, 2, 6, 78], ⟨279, true, (120797/1000000)⟩⟩, ⟨.polynomial 66, [17, 102, 93, 58, 16, 53, 83], ⟨146, true, (161601/500000)⟩⟩, ⟨.polynomial 67, [94, 21, 33, 54, 56, 103, 84], ⟨167, true, (36399/250000)⟩⟩]
def state97 : List Endpoint := [⟨167, true, (36399/250000)⟩, ⟨146, true, (161601/500000)⟩, ⟨279, true, (120797/1000000)⟩, ⟨359, true, (137471/1000000)⟩, ⟨345, true, (172407/1000000)⟩, ⟨259, true, (5117/31250)⟩, ⟨148, true, (116879/1000000)⟩, ⟨489, true, (47489/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 68, [92, 59, 91, 55, 15, 22, 81], ⟨179, true, (10037/40000)⟩⟩, ⟨.polynomial 14, [61, 96, 105, 20, 106, 67, 85], ⟨456, true, (157533/500000)⟩⟩, ⟨.polynomial 15, [106, 59, 104, 68, 24, 97, 86], ⟨567, true, (54133/250000)⟩⟩, ⟨.polynomial 17, [33, 98, 19, 17, 58, 39, 65], ⟨256, true, (63607/250000)⟩⟩, ⟨.polynomial 104, [19, 18, 107, 40, 33, 99, 66], ⟨269, true, (197721/1000000)⟩⟩, ⟨.polynomial 19, [49, 29, 105, 22, 13, 97, 79], ⟨47, true, (157533/1000000)⟩⟩, ⟨.polynomial 105, [14, 97, 13, 15, 29, 59, 82], ⟨347, true, (118991/1000000)⟩⟩, ⟨.polynomial 89, [34, 22, 62, 65, 33, 10, 86], ⟨125, true, (412113/1000000)⟩⟩]
def state98 : List Endpoint := [⟨125, true, (412113/1000000)⟩, ⟨347, true, (118991/1000000)⟩, ⟨47, true, (157533/1000000)⟩, ⟨269, true, (197721/1000000)⟩, ⟨256, true, (63607/250000)⟩, ⟨567, true, (54133/250000)⟩, ⟨456, true, (157533/500000)⟩, ⟨179, true, (10037/40000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨125, true, (412113/1000000)⟩, ⟨347, true, (118991/1000000)⟩, ⟨47, true, (157533/1000000)⟩, ⟨269, true, (197721/1000000)⟩, ⟨256, true, (63607/250000)⟩, ⟨567, true, (54133/250000)⟩, ⟨456, true, (157533/500000)⟩, ⟨179, true, (10037/40000)⟩, ⟨167, true, (36399/250000)⟩, ⟨146, true, (161601/500000)⟩, ⟨279, true, (120797/1000000)⟩, ⟨359, true, (137471/1000000)⟩, ⟨259, true, (5117/31250)⟩, ⟨148, true, (116879/1000000)⟩, ⟨48, true, (34897/200000)⟩, ⟨37, true, (35231/200000)⟩, ⟨357, true, (107177/1000000)⟩, ⟨16, true, (116933/1000000)⟩, ⟨69, true, (52549/500000)⟩, ⟨36, true, (156021/1000000)⟩, ⟨26, true, (119563/1000000)⟩, ⟨139, true, (434443/1000000)⟩, ⟨246, true, (76097/200000)⟩, ⟨245, true, (209381/500000)⟩, ⟨58, true, (505279/1000000)⟩, ⟨57, true, (20031/50000)⟩, ⟨25, true, (462637/1000000)⟩, ⟨39, true, (142049/200000)⟩, ⟨35, true, (142049/200000)⟩, ⟨57, false, (135161/250000)⟩, ⟨27, true, (88237/500000)⟩, ⟨17, true, (17671/50000)⟩, ⟨468, true, (26487/200000)⟩, ⟨147, true, (134759/500000)⟩, ⟨478, true, (25597/250000)⟩, ⟨169, true, (129141/1000000)⟩, ⟨679, true, (54327/250000)⟩, ⟨378, true, (134549/1000000)⟩, ⟨15, true, (163179/500000)⟩, ⟨239, true, (305787/1000000)⟩, ⟨45, true, (497301/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 35, 37, 38, 39, 41, 43, 49, 50, 52, 53, 56, 61, 63, 66, 68, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 100, [38, 56, 31, 11, 25, 21, 45], ⟨157, true, (30141/100000)⟩⟩, ⟨.polynomial 22, [72, 36, 40, 18, 28, 61, 49], ⟨136, true, (98873/500000)⟩⟩, ⟨.polynomial 90, [25, 67, 42, 61, 28, 36, 53], ⟨578, true, (192119/1000000)⟩⟩, ⟨.polynomial 72, [33, 5, 65], ⟨24, true, (427007/1000000)⟩⟩, ⟨.polynomial 24, [24, 73, 8], ⟨25, true, (466991/1000000)⟩⟩, ⟨.polynomial 73, [25, 22, 65], ⟨12, true, (41187/125000)⟩⟩, ⟨.polynomial 106, [26, 24, 9], ⟨29, true, (211191/500000)⟩⟩, ⟨.polynomial 26, [22, 9, 8], ⟨34, true, (452679/1000000)⟩⟩]
def state99 : List Endpoint := [⟨34, true, (452679/1000000)⟩, ⟨29, true, (211191/500000)⟩, ⟨12, true, (41187/125000)⟩, ⟨25, true, (466991/1000000)⟩, ⟨24, true, (427007/1000000)⟩, ⟨578, true, (192119/1000000)⟩, ⟨136, true, (98873/500000)⟩, ⟨157, true, (30141/100000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 74, [27, 25, 6], ⟨13, true, (4707/10000)⟩⟩, ⟨.polynomial 75, [54, 50, 30], ⟨13, false, (653887/1000000)⟩⟩, ⟨.polynomial 75, [1, 55, 51], ⟨139, false, (61763/100000)⟩⟩, ⟨.polynomial 27, [26, 76, 48], ⟨38, true, (50463/125000)⟩⟩, ⟨.polynomial 28, [27, 57, 68], ⟨79, false, (22807/40000)⟩⟩, ⟨.polynomial 29, [83, 82, 19], ⟨45, true, (250533/500000)⟩⟩, ⟨.polynomial 30, [84, 31, 23], ⟨14, true, (106627/200000)⟩⟩, ⟨.polynomial 76, [53, 56, 67], ⟨59, true, (85179/500000)⟩⟩]
def state100 : List Endpoint := [⟨59, true, (85179/500000)⟩, ⟨14, true, (106627/200000)⟩, ⟨45, true, (250533/500000)⟩, ⟨79, false, (22807/40000)⟩, ⟨38, true, (50463/125000)⟩, ⟨139, false, (61763/100000)⟩, ⟨13, false, (653887/1000000)⟩, ⟨13, true, (4707/10000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 31, [85, 83, 21], ⟨57, true, (100633/250000)⟩⟩, ⟨.polynomial 77, [34, 84, 25], ⟨17, true, (355529/1000000)⟩⟩, ⟨.polynomial 33, [85, 36, 54], ⟨79, true, (207703/500000)⟩⟩, ⟨.polynomial 78, [83, 80, 35], ⟨235, true, (293177/1000000)⟩⟩, ⟨.polynomial 34, [84, 30, 76], ⟨239, true, (306797/1000000)⟩⟩, ⟨.polynomial 36, [82, 80, 18], ⟨258, true, (378119/1000000)⟩⟩, ⟨.polynomial 94, [23, 79, 55], ⟨134, true, (481509/1000000)⟩⟩, ⟨.polynomial 79, [39, 80, 22], ⟨135, true, (501587/1000000)⟩⟩]
def state101 : List Endpoint := [⟨135, true, (501587/1000000)⟩, ⟨134, true, (481509/1000000)⟩, ⟨258, true, (378119/1000000)⟩, ⟨239, true, (306797/1000000)⟩, ⟨235, true, (293177/1000000)⟩, ⟨79, true, (207703/500000)⟩, ⟨17, true, (355529/1000000)⟩, ⟨57, true, (100633/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 37, [81, 80, 31], ⟨139, true, (17477/40000)⟩⟩, ⟨.polynomial 38, [7, 75], ⟨127, true, (25613/125000)⟩⟩, ⟨.polynomial 95, [12, 55], ⟨457, true, (118129/500000)⟩⟩, ⟨.polynomial 113, [7, 70], ⟨234, true, (11929/125000)⟩⟩, ⟨.polynomial 39, [22], ⟨15, true, (41187/125000)⟩⟩, ⟨.polynomial 101, [5], ⟨345, false, (498413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [81, 92, 32, 60, 18, 93, 88], ⟨378, true, (134877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [82, 93, 33, 61, 15, 43, 85], ⟨579, true, (119577/1000000)⟩⟩]
def state102 : List Endpoint := [⟨579, true, (119577/1000000)⟩, ⟨378, true, (134877/1000000)⟩, ⟨345, false, (498413/1000000)⟩, ⟨15, true, (41187/125000)⟩, ⟨234, true, (11929/125000)⟩, ⟨457, true, (118129/500000)⟩, ⟨127, true, (25613/125000)⟩, ⟨139, true, (17477/40000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [82, 92, 49, 52, 60, 12, 8], ⟨356, true, (110041/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [83, 93, 50, 53, 48, 97, 90], ⟨367, true, (110843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [84, 94, 51, 54, 17, 95, 33], ⟨567, true, (13557/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [85, 95, 52, 55, 59, 13, 88], ⟨568, true, (160499/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [86, 96, 53, 56, 17, 46, 43], ⟨679, true, (27489/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [86, 96, 102, 67, 107, 59, 69], ⟨467, true, (76453/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [85, 5, 107, 57, 65, 22], ⟨69, true, (26421/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [86, 55, 22, 54, 53, 97, 94], ⟨478, true, (102963/1000000)⟩⟩]
def state103 : List Endpoint := [⟨478, true, (102963/1000000)⟩, ⟨69, true, (26421/250000)⟩, ⟨467, true, (76453/500000)⟩, ⟨679, true, (27489/125000)⟩, ⟨568, true, (160499/500000)⟩, ⟨567, true, (13557/62500)⟩, ⟨367, true, (110843/1000000)⟩, ⟨356, true, (110041/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨478, true, (102963/1000000)⟩, ⟨69, true, (26421/250000)⟩, ⟨467, true, (76453/500000)⟩, ⟨679, true, (27489/125000)⟩, ⟨568, true, (160499/500000)⟩, ⟨567, true, (13557/62500)⟩, ⟨367, true, (110843/1000000)⟩, ⟨579, true, (119577/1000000)⟩, ⟨378, true, (134877/1000000)⟩, ⟨345, false, (498413/1000000)⟩, ⟨15, true, (41187/125000)⟩, ⟨234, true, (11929/125000)⟩, ⟨457, true, (118129/500000)⟩, ⟨127, true, (25613/125000)⟩, ⟨139, true, (17477/40000)⟩, ⟨134, true, (481509/1000000)⟩, ⟨239, true, (306797/1000000)⟩, ⟨17, true, (355529/1000000)⟩, ⟨57, true, (100633/250000)⟩, ⟨59, true, (85179/500000)⟩, ⟨14, true, (106627/200000)⟩, ⟨45, true, (250533/500000)⟩, ⟨79, false, (22807/40000)⟩, ⟨139, false, (61763/100000)⟩, ⟨13, false, (653887/1000000)⟩, ⟨13, true, (4707/10000)⟩, ⟨34, true, (452679/1000000)⟩, ⟨29, true, (211191/500000)⟩, ⟨12, true, (41187/125000)⟩, ⟨25, true, (466991/1000000)⟩, ⟨24, true, (427007/1000000)⟩, ⟨136, true, (98873/500000)⟩, ⟨125, true, (412113/1000000)⟩, ⟨347, true, (118991/1000000)⟩, ⟨47, true, (157533/1000000)⟩, ⟨256, true, (63607/250000)⟩, ⟨456, true, (157533/500000)⟩, ⟨359, true, (137471/1000000)⟩, ⟨148, true, (116879/1000000)⟩, ⟨37, true, (35231/200000)⟩, ⟨357, true, (107177/1000000)⟩, ⟨39, true, (142049/200000)⟩, ⟨35, true, (142049/200000)⟩, ⟨57, false, (135161/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 44, 46, 51, 53, 55, 56, 67, 68, 69, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 40, 18, 39, 67, 14, 53], ⟨179, true, (62737/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [50, 9, 65, 40, 21, 16, 39], ⟨147, true, (13719/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [49, 38, 70, 71, 32, 31], ⟨26, true, (24099/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [50, 39, 71, 72, 29, 45], ⟨36, true, (156741/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [47, 9, 70, 72, 14, 21], ⟨16, true, (23567/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [27, 8, 6, 71, 75, 68, 21], ⟨236, true, (127871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [52, 18, 67, 68, 34, 26, 16], ⟨17, true, (178471/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [30, 6, 63, 64, 77, 35, 34], ⟨27, true, (178207/1000000)⟩⟩]
def state104 : List Endpoint := [⟨27, true, (178207/1000000)⟩, ⟨17, true, (178471/500000)⟩, ⟨236, true, (127871/1000000)⟩, ⟨16, true, (23567/200000)⟩, ⟨36, true, (156741/1000000)⟩, ⟨26, true, (24099/200000)⟩, ⟨147, true, (13719/50000)⟩, ⟨179, true, (62737/250000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,3, false⟩, [31, 7, 64, 65, 33, 49], ⟨37, true, (177821/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,5, false⟩, [32, 8, 65, 66, 59, 19, 28], ⟨57, false, (67159/125000)⟩⟩, ⟨.polynomial 42, [76, 16], ⟨35, true, (710693/1000000)⟩⟩, ⟨.polynomial 43, [77, 17], ⟨39, true, (710693/1000000)⟩⟩, ⟨.polynomial 44, [4, 46, 74], ⟨24, true, (21437/50000)⟩⟩, ⟨.polynomial 80, [10, 81, 48], ⟨25, true, (467923/1000000)⟩⟩, ⟨.polynomial 46, [5, 48, 47], ⟨34, true, (90869/200000)⟩⟩, ⟨.polynomial 47, [11, 10, 46], ⟨13, true, (236161/500000)⟩⟩]
def state105 : List Endpoint := [⟨13, true, (236161/500000)⟩, ⟨34, true, (90869/200000)⟩, ⟨25, true, (467923/1000000)⟩, ⟨24, true, (21437/50000)⟩, ⟨39, true, (710693/1000000)⟩, ⟨35, true, (710693/1000000)⟩, ⟨57, false, (67159/125000)⟩, ⟨37, true, (177821/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 50, [84, 82, 21], ⟨57, true, (12591/31250)⟩⟩, ⟨.polynomial 50, [7, 85, 83], ⟨567, false, (43909/125000)⟩⟩, ⟨.polynomial 51, [86, 83, 22], ⟨58, true, (253499/500000)⟩⟩, ⟨.polynomial 53, [81, 80, 31], ⟨245, true, (211129/500000)⟩⟩, ⟨.polynomial 84, [82, 33, 18], ⟨124, true, (143071/250000)⟩⟩, ⟨.polynomial 92, [54, 78, 19], ⟨134, true, (486371/1000000)⟩⟩, ⟨.polynomial 58, [79, 78, 21], ⟨139, true, (109237/250000)⟩⟩, ⟨.polynomial 59, [10, 91, 9, 92, 70], ⟨26, true, (60427/500000)⟩⟩]
def state106 : List Endpoint := [⟨26, true, (60427/500000)⟩, ⟨139, true, (109237/250000)⟩, ⟨134, true, (486371/1000000)⟩, ⟨124, true, (143071/250000)⟩, ⟨245, true, (211129/500000)⟩, ⟨58, true, (253499/500000)⟩, ⟨567, false, (43909/125000)⟩, ⟨57, true, (12591/31250)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨26, true, (60427/500000)⟩, ⟨139, true, (109237/250000)⟩, ⟨134, true, (486371/1000000)⟩, ⟨124, true, (143071/250000)⟩, ⟨245, true, (211129/500000)⟩, ⟨58, true, (253499/500000)⟩, ⟨567, false, (43909/125000)⟩, ⟨57, true, (12591/31250)⟩, ⟨13, true, (236161/500000)⟩, ⟨34, true, (90869/200000)⟩, ⟨25, true, (467923/1000000)⟩, ⟨39, true, (710693/1000000)⟩, ⟨35, true, (710693/1000000)⟩, ⟨57, false, (67159/125000)⟩, ⟨37, true, (177821/1000000)⟩, ⟨17, true, (178471/500000)⟩, ⟨236, true, (127871/1000000)⟩, ⟨478, true, (102963/1000000)⟩, ⟨467, true, (76453/500000)⟩, ⟨367, true, (110843/1000000)⟩, ⟨579, true, (119577/1000000)⟩, ⟨378, true, (134877/1000000)⟩, ⟨345, false, (498413/1000000)⟩, ⟨15, true, (41187/125000)⟩, ⟨234, true, (11929/125000)⟩, ⟨457, true, (118129/500000)⟩, ⟨59, true, (85179/500000)⟩, ⟨45, true, (250533/500000)⟩, ⟨139, false, (61763/100000)⟩, ⟨13, false, (653887/1000000)⟩, ⟨125, true, (412113/1000000)⟩, ⟨359, true, (137471/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 24, 26, 30, 31, 32, 33, 34, 35, 36, 43, 45, 47, 48, 56, 61, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 1, [9, 52, 12, 53, 34], ⟨36, true, (78513/500000)⟩⟩, ⟨.polynomial 85, [0, 27, 12, 53, 37], ⟨69, true, (105927/1000000)⟩⟩, ⟨.polynomial 107, [25, 52, 54, 17, 15], ⟨16, true, (5941/50000)⟩⟩, ⟨.polynomial 61, [15, 45, 17, 34, 38], ⟨357, true, (107871/1000000)⟩⟩, ⟨.polynomial 4, [12, 46, 15, 47, 32], ⟨37, true, (178133/1000000)⟩⟩, ⟨.polynomial 103, [14, 46, 32, 49, 27], ⟨48, true, (5571/31250)⟩⟩, ⟨.polynomial 114, [30, 47, 10, 50, 28], ⟨248, true, (24149/250000)⟩⟩, ⟨.polynomial 111, [17, 47, 33, 11, 41], ⟨259, true, (167321/1000000)⟩⟩]
def state107 : List Endpoint := [⟨259, true, (167321/1000000)⟩, ⟨248, true, (24149/250000)⟩, ⟨48, true, (5571/31250)⟩, ⟨37, true, (178133/1000000)⟩, ⟨357, true, (107871/1000000)⟩, ⟨16, true, (5941/50000)⟩, ⟨69, true, (105927/1000000)⟩, ⟨36, true, (78513/500000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 115, [4, 26, 27, 33, 14], ⟨347, true, (60753/500000)⟩⟩, ⟨.polynomial 8, [56, 20, 29, 63, 1, 4, 45], ⟨279, true, (1221/10000)⟩⟩, ⟨.polynomial 68, [53, 36, 52, 33, 11, 17, 46], ⟨179, true, (50779/200000)⟩⟩, ⟨.polynomial 14, [38, 57, 63, 14, 64, 41, 48], ⟨456, true, (318749/1000000)⟩⟩, ⟨.polynomial 104, [13, 12, 63, 28, 23, 58, 41], ⟨269, true, (25003/125000)⟩⟩, ⟨.polynomial 19, [30, 21, 62, 15, 7, 56, 46], ⟨47, true, (160063/1000000)⟩⟩, ⟨.polynomial 116, [23, 53, 41, 15, 36, 46, 50], ⟨149, true, (78203/500000)⟩⟩, ⟨.polynomial 90, [19, 64, 42, 60, 25, 32, 53], ⟨578, true, (6071/31250)⟩⟩]
def state108 : List Endpoint := [⟨578, true, (6071/31250)⟩, ⟨149, true, (78203/500000)⟩, ⟨47, true, (160063/1000000)⟩, ⟨269, true, (25003/125000)⟩, ⟨456, true, (318749/1000000)⟩, ⟨179, true, (50779/200000)⟩, ⟨279, true, (1221/10000)⟩, ⟨347, true, (60753/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨578, true, (6071/31250)⟩, ⟨149, true, (78203/500000)⟩, ⟨47, true, (160063/1000000)⟩, ⟨269, true, (25003/125000)⟩, ⟨456, true, (318749/1000000)⟩, ⟨179, true, (50779/200000)⟩, ⟨279, true, (1221/10000)⟩, ⟨347, true, (60753/500000)⟩, ⟨259, true, (167321/1000000)⟩, ⟨248, true, (24149/250000)⟩, ⟨48, true, (5571/31250)⟩, ⟨37, true, (178133/1000000)⟩, ⟨357, true, (107871/1000000)⟩, ⟨16, true, (5941/50000)⟩, ⟨69, true, (105927/1000000)⟩, ⟨26, true, (60427/500000)⟩, ⟨245, true, (211129/500000)⟩, ⟨58, true, (253499/500000)⟩, ⟨39, true, (710693/1000000)⟩, ⟨35, true, (710693/1000000)⟩, ⟨378, true, (134877/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 27, 28, 37, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 73, [15, 13, 27], ⟨12, true, (166337/500000)⟩⟩, ⟨.polynomial 106, [16, 15, 4], ⟨29, true, (85361/200000)⟩⟩, ⟨.polynomial 26, [13, 4, 9], ⟨34, true, (229851/500000)⟩⟩, ⟨.polynomial 27, [14, 33, 23], ⟨38, true, (40601/100000)⟩⟩, ⟨.polynomial 29, [36, 35, 8], ⟨45, true, (504749/1000000)⟩⟩, ⟨.polynomial 78, [34, 33, 17], ⟨235, true, (293871/1000000)⟩⟩, ⟨.polynomial 34, [35, 12, 29], ⟨239, true, (3081/10000)⟩⟩, ⟨.polynomial 36, [35, 33, 7], ⟨258, true, (23767/62500)⟩⟩]
def state109 : List Endpoint := [⟨258, true, (23767/62500)⟩, ⟨239, true, (3081/10000)⟩, ⟨235, true, (293871/1000000)⟩, ⟨45, true, (504749/1000000)⟩, ⟨38, true, (40601/100000)⟩, ⟨34, true, (229851/500000)⟩, ⟨29, true, (85361/200000)⟩, ⟨12, true, (166337/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 37, [32, 31, 13], ⟨139, true, (87979/200000)⟩⟩, ⟨.polynomial 39, [8], ⟨15, true, (166337/500000)⟩⟩]
def state110 : List Endpoint := [⟨15, true, (166337/500000)⟩, ⟨139, true, (87979/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-85361/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-166337/500000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-40601/100000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-229851/500000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-710693/1000000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-710693/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-5571/31250),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-253499/500000),[])]
def factor8 : Polynomial := [((495251/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-166337/500000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[1]), ((-293871/1000000),[])]
def factor11 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-3081/10000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-24149/250000),[])]
def factor13 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-23767/62500),[])]
def factor14 : Polynomial := [((288871/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor15 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-167321/1000000),[])]
def factor16 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-87979/200000),[])]
def factor18 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor19 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-78203/500000),[])]
def factor20 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (85361/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((85361/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (166337/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((166337/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (40601/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((40601/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (229851/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((229851/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (710693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((710693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (710693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((710693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (5571/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((5571/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (253499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((253499/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (504749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((504749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (166337/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((166337/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (293871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((293871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (3081/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((3081/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (24149/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((24149/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (23767/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((23767/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (211129/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((211129/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (167321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((167321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (87979/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((87979/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (78203/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((78203/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(74629/250000)), ((88361/200000),(113679/200000)), ((149981/200000),(795757/1000000)), ((396507/500000),(220/251)), ((88361/200000),(668583/1000000)), ((175371/250000),(806527/1000000)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((48809/50000),1), ((105289/250000),(126159/250000)), ((144229/500000),(113567/250000)), ((221073/250000),(478397/500000))]

def box0 : Box := [((31/251),(74629/250000)), ((88361/200000),(31657/55000)), ((80017/125000),(220/251)), ((241207/500000),(220/251)), ((23343/55000),(220/251)), ((175371/250000),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((702049/1000000),1), ((105289/250000),(31657/55000)), ((31/251),(31657/55000)), ((741519/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(3888/15625)⟩, ⟨0,13,true,(741519/1000000)⟩, ⟨1,0,false,(74629/250000)⟩, ⟨1,1,true,(88361/200000)⟩, ⟨1,5,true,(175371/250000)⟩, ⟨2,11,true,(105289/250000)⟩, ⟨3,3,true,(241207/500000)⟩, ⟨4,2,true,(80017/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(74629/250000)), ((88361/200000),(113679/200000)), ((183919/250000),(220/251)), ((149857/250000),(220/251)), ((88361/200000),(156221/200000)), ((175371/250000),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((722567/1000000),1), ((105289/250000),(31657/55000)), ((31/251),(31657/55000)), ((853237/1000000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(729731/1000000)⟩, ⟨5,13,true,(853237/1000000)⟩, ⟨6,3,true,(149857/250000)⟩, ⟨7,10,true,(722567/1000000)⟩, ⟨8,4,false,(156221/200000)⟩, ⟨9,4,true,(88361/200000)⟩, ⟨10,2,true,(183919/250000)⟩, ⟨11,1,false,(113679/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(74629/250000)), ((88361/200000),(113679/200000)), ((149981/200000),(795757/1000000)), ((396507/500000),(220/251)), ((88361/200000),(668583/1000000)), ((175371/250000),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((48809/50000),1), ((105289/250000),(31657/55000)), ((31/251),(250631/500000)), ((853237/1000000),1)]
def cutGroup2 : List Cut := [⟨11,2,true,(149981/200000)⟩, ⟨12,10,true,(32809/40000)⟩, ⟨13,10,true,(822077/1000000)⟩, ⟨14,4,false,(668583/1000000)⟩, ⟨15,12,false,(250631/500000)⟩, ⟨16,2,false,(795757/1000000)⟩, ⟨16,3,true,(396507/500000)⟩, ⟨16,10,true,(48809/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨16,11,false,(126159/250000)⟩, ⟨17,12,true,(144229/500000)⟩, ⟨18,12,false,(113567/250000)⟩, ⟨18,13,false,(478397/500000)⟩, ⟨19,5,false,(806527/1000000)⟩, ⟨19,13,true,(221073/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor20.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor20 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hCFQ hCQS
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact coordinate_false p hbox hs hstate110


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpppp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppppm
