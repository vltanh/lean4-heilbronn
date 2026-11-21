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

/-! The scalar contradiction of the HA/CR route Rmppppppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppppp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,9,0) true, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb21 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,1) false) :: (Bracket.fact (7,8,2) false) :: tb15
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨17, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((1778931/3137500))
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
    cap_seed hs (0,1,7) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((41580/63001))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 3 1 7
def clause : Clause := [[(-1,[123, 78]), (-1,[137, 28]), (1,[127, 38]), (-1,[237, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(-1,[237, 89]), (-1,[379, 28]), (1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (1,[479, 28]), (-1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (1,[456, 12]), (-1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 5 6 7
def clause : Clause := [[(-1,[56, 127]), (1,[567, 12]), (-1,[67, 125]), (-1,[57, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (1,[568, 12]), (-1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(1,[12, 679]), (-1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 5 2 4 6 9
def clause : Clause := [[(-1,[246, 59]), (1,[469, 25]), (-1,[269, 45]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (1,[167, 25]), (-1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (1,[168, 25]), (-1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 5 2 6 8 9
def clause : Clause := [[(-1,[268, 59]), (1,[689, 25]), (-1,[289, 56]), (-1,[269, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [[(-1,[234, 78]), (1,[347, 28]), (-1,[247, 38]), (-1,[237, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (1,[578, 24]), (-1,[78, 245]), (-1,[58, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(1,[35, 178]), (-1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,0,2,3,1⟩
def clause : Clause := [[(-1,[25, 135]), (1,[35, 125]), (-1,[15, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 7 8 0 2 4 5
def clause : Clause := [[(1,[24, 578]), (-1,[245, 78]), (-1,[45, 278]), (-1,[25, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (1,[268, 347]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(-1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(-1,[45]), (-1,[59]), (1,[49]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨0,5,6,7,9⟩
def clause : Clause := [[(-1,[56, 79]), (1,[57, 69]), (-1,[59, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 7 0 2 1 8
def clause : Clause := [[(-1,[12, 378]), (1,[128, 37]), (-1,[18, 237]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(1,[24, 789]), (-1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.supportPent (5,4,8,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(-1,[15]), (1,[16]), (-1,[56]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    signed_clause hs C105.terms (by
      have h := p.upper_area.2
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,7,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 81, 57], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [17, 89, 86], ⟨456, false, (63/125)⟩⟩, ⟨.polynomial 2, [99, 88, 98, 93, 21], ⟨25, true, (153241/500000)⟩⟩, ⟨.polynomial 2, [100, 89, 99, 94, 28], ⟨13, true, (9161/31250)⟩⟩, ⟨.polynomial 3, [101, 86, 97, 95, 29], ⟨39, true, (9161/31250)⟩⟩, ⟨.polynomial 4, [97, 90, 96, 93, 21], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 5, [97, 84, 2, 88, 23], ⟨15, true, (109379/1000000)⟩⟩, ⟨.polynomial 6, [104, 67, 103, 77, 32], ⟨123, true, (150941/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (150941/1000000)⟩, ⟨15, true, (109379/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨39, true, (9161/31250)⟩, ⟨13, true, (9161/31250)⟩, ⟨25, true, (153241/500000)⟩, ⟨456, false, (63/125)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [105, 66, 101, 78, 33], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 8, [100, 48, 4, 53, 11], ⟨37, true, (121921/1000000)⟩⟩, ⟨.polynomial 9, [101, 40, 3, 53, 14], ⟨59, true, (108453/1000000)⟩⟩, ⟨.polynomial 10, [7, 41, 89, 57, 24], ⟨139, true, (20589/200000)⟩⟩, ⟨.polynomial 11, [88, 64, 87, 65, 11], ⟨689, true, (69917/500000)⟩⟩, ⟨.polynomial 12, [103, 50, 96, 60, 16], ⟨48, true, (19549/200000)⟩⟩, ⟨.polynomial 13, [6, 99, 71, 105, 83, 7, 39], ⟨136, true, (1029/8000)⟩⟩, ⟨.polynomial 14, [64, 89, 50, 5, 62, 95, 16], ⟨47, true, (112993/1000000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (112993/1000000)⟩, ⟨136, true, (1029/8000)⟩, ⟨48, true, (19549/200000)⟩, ⟨689, true, (69917/500000)⟩, ⟨139, true, (20589/200000)⟩, ⟨59, true, (108453/1000000)⟩, ⟨37, true, (121921/1000000)⟩, ⟨239, true, (125347/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 90, 58, 110, 84, 95, 34], ⟨127, true, (7207/62500)⟩⟩, ⟨.polynomial 16, [85, 89, 56, 111, 8, 91, 35], ⟨279, true, (111149/1000000)⟩⟩, ⟨.polynomial 17, [84, 92, 77, 4, 81, 101, 41], ⟨457, true, (108423/1000000)⟩⟩, ⟨.polynomial 18, [82, 91, 1, 5, 80, 93, 42], ⟨479, true, (111577/1000000)⟩⟩, ⟨.polynomial 19, [64, 92, 59, 103, 63, 94, 38], ⟨579, true, (136141/1000000)⟩⟩, ⟨.polynomial 20, [86, 96, 78, 108, 85, 99, 43], ⟨146, true, (2593/15625)⟩⟩, ⟨.polynomial 21, [68, 97, 7, 11, 67, 100, 39], ⟨156, true, (96001/1000000)⟩⟩, ⟨.polynomial 22, [103, 85, 97, 88, 102, 86, 49], ⟨178, true, (138433/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (138433/1000000)⟩, ⟨156, true, (96001/1000000)⟩, ⟨146, true, (2593/15625)⟩, ⟨579, true, (136141/1000000)⟩, ⟨479, true, (111577/1000000)⟩, ⟨457, true, (108423/1000000)⟩, ⟨279, true, (111149/1000000)⟩, ⟨127, true, (7207/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [98, 85, 96, 87, 97, 86, 50], ⟨789, true, (112813/1000000)⟩⟩, ⟨.polynomial 24, [114, 82, 110, 90, 113, 85, 49], ⟨456, true, (110613/500000)⟩⟩, ⟨.polynomial 25, [114, 81, 101, 91, 113, 83, 50], ⟨469, true, (564/3125)⟩⟩, ⟨.polynomial 26, [112, 10, 104, 87, 111, 84, 51], ⟨567, true, (145313/1000000)⟩⟩, ⟨.polynomial 27, [113, 84, 104, 88, 111, 85, 52], ⟨568, true, (180437/1000000)⟩⟩, ⟨.polynomial 28, [120, 86, 75, 124, 22, 98, 48], ⟨256, true, (87421/500000)⟩⟩, ⟨.polynomial 29, [81, 26, 104, 22, 124, 72, 31], ⟨27, true, (4873/50000)⟩⟩, ⟨.polynomial 30, [128, 8, 101, 112, 122, 88, 56], ⟨136, true, (72041/500000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (72041/500000)⟩, ⟨27, true, (4873/50000)⟩, ⟨256, true, (87421/500000)⟩, ⟨568, true, (180437/1000000)⟩, ⟨567, true, (145313/1000000)⟩, ⟨469, true, (564/3125)⟩, ⟨456, true, (110613/500000)⟩, ⟨789, true, (112813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [129, 61, 102, 107, 123, 84, 57], ⟨369, true, (71839/500000)⟩⟩, ⟨.polynomial 32, [83, 107, 122, 73, 124, 66, 54], ⟨578, true, (2441/20000)⟩⟩, ⟨.polynomial 33, [131, 13, 104, 107, 31, 73, 54], ⟨279, true, (135773/1000000)⟩⟩, ⟨.polynomial 34, [92, 108, 116, 0, 130, 63, 59], ⟨679, true, (108957/1000000)⟩⟩, ⟨.polynomial 35, [131, 121, 6], ⟨25, true, (180421/500000)⟩⟩, ⟨.polynomial 36, [6, 111, 88], ⟨28, true, (14173/50000)⟩⟩, ⟨.polynomial 37, [28, 22, 86], ⟨34, true, (163957/500000)⟩⟩, ⟨.polynomial 38, [33, 114, 6], ⟨39, true, (73669/200000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (73669/200000)⟩, ⟨34, true, (163957/500000)⟩, ⟨28, true, (14173/50000)⟩, ⟨25, true, (180421/500000)⟩, ⟨679, true, (108957/1000000)⟩, ⟨279, true, (135773/1000000)⟩, ⟨578, true, (2441/20000)⟩, ⟨369, true, (71839/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨39, true, (73669/200000)⟩, ⟨34, true, (163957/500000)⟩, ⟨28, true, (14173/50000)⟩, ⟨25, true, (180421/500000)⟩, ⟨679, true, (108957/1000000)⟩, ⟨279, true, (135773/1000000)⟩, ⟨578, true, (2441/20000)⟩, ⟨136, true, (72041/500000)⟩, ⟨256, true, (87421/500000)⟩, ⟨568, true, (180437/1000000)⟩, ⟨567, true, (145313/1000000)⟩, ⟨469, true, (564/3125)⟩, ⟨456, true, (110613/500000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨146, true, (2593/15625)⟩, ⟨579, true, (136141/1000000)⟩, ⟨479, true, (111577/1000000)⟩, ⟨457, true, (108423/1000000)⟩, ⟨47, true, (112993/1000000)⟩, ⟨48, true, (19549/200000)⟩, ⟨689, true, (69917/500000)⟩, ⟨139, true, (20589/200000)⟩, ⟨59, true, (108453/1000000)⟩, ⟨37, true, (121921/1000000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨17, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 26, 27, 28, 29, 30, 31, 34, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 91, 93, 94, 97, 99, 100, 102, 103, 104, 105, 107, 108, 110, 111, 114, 115, 116, 117, 118, 120, 121, 125, 128, 131, 135, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [24, 87, 65], ⟨38, true, (307921/1000000)⟩⟩, ⟨.polynomial 40, [96, 95, 13], ⟨45, true, (203613/500000)⟩⟩, ⟨.polynomial 41, [97, 95, 17], ⟨14, true, (21997/62500)⟩⟩, ⟨.polynomial 42, [98, 91, 14], ⟨49, true, (4581/12500)⟩⟩, ⟨.polynomial 43, [98, 94, 14], ⟨57, true, (331313/1000000)⟩⟩, ⟨.polynomial 44, [99, 94, 14], ⟨58, true, (366437/1000000)⟩⟩, ⟨.polynomial 45, [96, 94, 10], ⟨79, true, (294957/1000000)⟩⟩, ⟨.polynomial 46, [96, 95, 28], ⟨89, true, (162917/500000)⟩⟩]
def state5 : List Endpoint := [⟨89, true, (162917/500000)⟩, ⟨79, true, (294957/1000000)⟩, ⟨58, true, (366437/1000000)⟩, ⟨57, true, (331313/1000000)⟩, ⟨49, true, (4581/12500)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨38, true, (307921/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [88, 85, 26], ⟨245, true, (294423/1000000)⟩⟩, ⟨.polynomial 48, [89, 14, 26], ⟨249, true, (6807/20000)⟩⟩, ⟨.polynomial 49, [87, 83, 16], ⟨258, true, (6161/20000)⟩⟩, ⟨.polynomial 50, [84, 16, 24], ⟨289, true, (170793/500000)⟩⟩, ⟨.polynomial 51, [83, 76, 29], ⟨349, true, (297577/1000000)⟩⟩, ⟨.polynomial 52, [81, 77, 29], ⟨359, true, (322141/1000000)⟩⟩, ⟨.polynomial 53, [79, 78, 27], ⟨389, true, (298813/1000000)⟩⟩, ⟨.polynomial 54, [113, 54], ⟨27, true, (49501/500000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (49501/500000)⟩, ⟨389, true, (298813/1000000)⟩, ⟨359, true, (322141/1000000)⟩, ⟨349, true, (297577/1000000)⟩, ⟨289, true, (170793/500000)⟩, ⟨258, true, (6161/20000)⟩, ⟨249, true, (6807/20000)⟩, ⟨245, true, (294423/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [108, 67], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 56, [3, 45], ⟨589, true, (104861/1000000)⟩⟩, ⟨.polynomial 57, [116], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 58, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [73, 100, 39, 4, 72, 64], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [74, 101, 40, 5, 20, 104, 91], ⟨378, true, (121967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [75, 102, 41, 6, 3, 100, 85], ⟨157, true, (42641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [75, 31, 117, 120, 76, 61], ⟨246, false, (597/1000)⟩⟩]
def state7 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨157, true, (42641/250000)⟩, ⟨378, true, (121967/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨589, true, (104861/1000000)⟩, ⟨127, true, (80399/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [76, 32, 118, 121, 44, 103, 86], ⟨468, true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [76, 101, 118, 122, 121, 110, 94], ⟨356, true, (402043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [77, 102, 119, 123, 50, 110, 93], ⟨367, true, (19841/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [78, 103, 120, 124, 27, 52, 49], ⟨369, true, (164701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [79, 104, 121, 125, 25, 110], ⟨146, true, (88089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [80, 105, 122, 126, 25, 19, 88], ⟨469, true, (204759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [81, 106, 123, 127, 25, 107, 7], ⟨567, true, (8039/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [82, 107, 124, 128, 25, 20, 88], ⟨568, true, (26713/100000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (26713/100000)⟩, ⟨567, true, (8039/50000)⟩, ⟨469, true, (204759/1000000)⟩, ⟨146, true, (88089/500000)⟩, ⟨369, true, (164701/1000000)⟩, ⟨367, true, (19841/200000)⟩, ⟨356, true, (402043/1000000)⟩, ⟨468, true, (47101/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [83, 108, 125, 129, 25, 37, 87], ⟨679, true, (145513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [84, 109, 126, 130, 25, 21, 87], ⟨689, true, (98151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [84, 107, 121, 18, 32, 25, 96], ⟨457, true, (178259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [85, 108, 122, 19, 130, 116, 10], ⟨467, true, (24793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [83, 10, 130, 62, 81, 67], ⟨368, false, (504961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 11, 131, 63, 128, 59, 93], ⟨169, true, (18811/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 106, 33, 62, 58, 108, 100], ⟨478, true, (93503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 107, 34, 63, 130, 61, 95], ⟨179, true, (96759/1000000)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (96759/1000000)⟩, ⟨478, true, (93503/1000000)⟩, ⟨169, true, (18811/200000)⟩, ⟨368, false, (504961/1000000)⟩, ⟨467, true, (24793/200000)⟩, ⟨457, true, (178259/1000000)⟩, ⟨689, true, (98151/500000)⟩, ⟨679, true, (145513/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨179, true, (96759/1000000)⟩, ⟨478, true, (93503/1000000)⟩, ⟨169, true, (18811/200000)⟩, ⟨368, false, (504961/1000000)⟩, ⟨467, true, (24793/200000)⟩, ⟨457, true, (178259/1000000)⟩, ⟨689, true, (98151/500000)⟩, ⟨679, true, (145513/1000000)⟩, ⟨568, true, (26713/100000)⟩, ⟨567, true, (8039/50000)⟩, ⟨469, true, (204759/1000000)⟩, ⟨146, true, (88089/500000)⟩, ⟨369, true, (164701/1000000)⟩, ⟨367, true, (19841/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨378, true, (121967/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨589, true, (104861/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨389, true, (298813/1000000)⟩, ⟨359, true, (322141/1000000)⟩, ⟨349, true, (297577/1000000)⟩, ⟨89, true, (162917/500000)⟩, ⟨49, true, (4581/12500)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨39, true, (73669/200000)⟩, ⟨34, true, (163957/500000)⟩, ⟨28, true, (14173/50000)⟩, ⟨25, true, (180421/500000)⟩, ⟨279, true, (135773/1000000)⟩, ⟨136, true, (72041/500000)⟩, ⟨456, true, (110613/500000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨47, true, (112993/1000000)⟩, ⟨59, true, (108453/1000000)⟩, ⟨37, true, (121921/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 32, 36, 37, 38, 40, 41, 42, 43, 45, 47, 52, 54, 59, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 138, 139] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 33, 100, 39, 37, 22, 66], ⟨569, true, (64331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [57, 16, 96, 39, 27, 82, 71], ⟨147, true, (204259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [58, 17, 97, 40, 27, 25, 70], ⟨479, true, (184613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [59, 18, 98, 41, 21, 81, 70], ⟨157, true, (264467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 8,9, false⟩, [60, 19, 99, 42, 28, 25], ⟨789, true, (118109/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 39, 106, 107, 34, 108], ⟨36, true, (17217/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [61, 40, 107, 108, 60, 79], ⟨146, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [61, 18, 107, 109, 102, 8, 42], ⟨678, true, (98673/1000000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (98673/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨36, true, (17217/125000)⟩, ⟨789, true, (118109/1000000)⟩, ⟨157, true, (264467/1000000)⟩, ⟨479, true, (184613/1000000)⟩, ⟨147, true, (204259/1000000)⟩, ⟨569, true, (64331/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [24, 17, 106, 109, 113, 101, 100], ⟨236, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [59, 7, 29, 98, 72, 64, 27], ⟨57, false, (117437/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [24, 14, 94, 99, 101, 89, 85], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 9, 87, 91, 33, 82, 77], ⟨579, true, (146399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,3, false⟩, [55, 0, 86, 89, 115, 40], ⟨37, true, (16401/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [55, 48, 2, 89, 118, 117, 43], ⟨27, true, (3031/20000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [56, 49, 3, 90, 5, 99, 97], ⟨267, true, (61941/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,9, false⟩, [18, 7, 4, 28, 37, 14, 34], ⟨579, true, (38267/250000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (38267/250000)⟩, ⟨267, true, (61941/500000)⟩, ⟨27, true, (3031/20000)⟩, ⟨37, true, (16401/125000)⟩, ⟨579, true, (146399/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨57, false, (117437/200000)⟩, ⟨236, true, (60987/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [43, 74], ⟨345, true, (130641/1000000)⟩⟩, ⟨.polynomial 60, [115, 30], ⟨35, true, (139811/200000)⟩⟩, ⟨.polynomial 61, [4, 54, 107], ⟨24, true, (357543/1000000)⟩⟩, ⟨.polynomial 62, [5, 114, 101], ⟨28, true, (6751/20000)⟩⟩, ⟨.polynomial 63, [7, 56, 100], ⟨34, true, (337201/1000000)⟩⟩, ⟨.polynomial 64, [15, 121, 54], ⟨13, true, (187409/500000)⟩⟩, ⟨.polynomial 65, [9, 117, 11], ⟨38, true, (173091/500000)⟩⟩, ⟨.polynomial 66, [17, 119, 35], ⟨39, true, (395437/1000000)⟩⟩]
def state12 : List Endpoint := [⟨39, true, (395437/1000000)⟩, ⟨38, true, (173091/500000)⟩, ⟨13, true, (187409/500000)⟩, ⟨34, true, (337201/1000000)⟩, ⟨28, true, (6751/20000)⟩, ⟨24, true, (357543/1000000)⟩, ⟨35, true, (139811/200000)⟩, ⟨345, true, (130641/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨39, true, (395437/1000000)⟩, ⟨38, true, (173091/500000)⟩, ⟨13, true, (187409/500000)⟩, ⟨34, true, (337201/1000000)⟩, ⟨28, true, (6751/20000)⟩, ⟨24, true, (357543/1000000)⟩, ⟨35, true, (139811/200000)⟩, ⟨345, true, (130641/1000000)⟩, ⟨579, true, (38267/250000)⟩, ⟨267, true, (61941/500000)⟩, ⟨27, true, (3031/20000)⟩, ⟨378, true, (60987/500000)⟩, ⟨57, false, (117437/200000)⟩, ⟨236, true, (60987/500000)⟩, ⟨678, true, (98673/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨789, true, (118109/1000000)⟩, ⟨157, true, (264467/1000000)⟩, ⟨479, true, (184613/1000000)⟩, ⟨179, true, (96759/1000000)⟩, ⟨478, true, (93503/1000000)⟩, ⟨169, true, (18811/200000)⟩, ⟨467, true, (24793/200000)⟩, ⟨457, true, (178259/1000000)⟩, ⟨689, true, (98151/500000)⟩, ⟨679, true, (145513/1000000)⟩, ⟨568, true, (26713/100000)⟩, ⟨567, true, (8039/50000)⟩, ⟨469, true, (204759/1000000)⟩, ⟨369, true, (164701/1000000)⟩, ⟨367, true, (19841/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨45, true, (203613/500000)⟩, ⟨25, true, (180421/500000)⟩, ⟨279, true, (135773/1000000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 41, 42, 44, 51, 55, 56, 59, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 98, 100, 101, 103, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 129] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [92, 86, 28], ⟨49, true, (390759/1000000)⟩⟩, ⟨.polynomial 68, [92, 89, 28], ⟨57, true, (17339/50000)⟩⟩, ⟨.polynomial 69, [93, 89, 28], ⟨58, true, (45313/100000)⟩⟩, ⟨.polynomial 70, [91, 89, 28], ⟨79, true, (331513/1000000)⟩⟩, ⟨.polynomial 71, [91, 90, 28], ⟨89, true, (191151/500000)⟩⟩, ⟨.polynomial 72, [84, 81, 28], ⟨245, true, (364259/1000000)⟩⟩, ⟨.polynomial 73, [85, 15, 28], ⟨246, true, (340847/1000000)⟩⟩, ⟨.polynomial 74, [86, 44, 25], ⟨249, true, (206693/500000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (206693/500000)⟩, ⟨246, true, (340847/1000000)⟩, ⟨245, true, (364259/1000000)⟩, ⟨89, true, (191151/500000)⟩, ⟨79, true, (331513/1000000)⟩, ⟨58, true, (45313/100000)⟩, ⟨57, true, (17339/50000)⟩, ⟨49, true, (390759/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [42, 82, 46], ⟨128, true, (392231/1000000)⟩⟩, ⟨.polynomial 76, [18, 83, 23], ⟨268, true, (63111/200000)⟩⟩, ⟨.polynomial 77, [84, 47, 26], ⟨289, true, (173441/500000)⟩⟩, ⟨.polynomial 78, [82, 81, 28], ⟨135, true, (450467/1000000)⟩⟩, ⟨.polynomial 79, [83, 81, 20], ⟨359, true, (84767/250000)⟩⟩, ⟨.polynomial 80, [83, 24, 51], ⟨138, true, (353407/1000000)⟩⟩, ⟨.polynomial 81, [44, 25, 28], ⟨368, true, (79963/250000)⟩⟩, ⟨.polynomial 82, [20, 106, 51, 107, 68], ⟨26, true, (3873/40000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (3873/40000)⟩, ⟨368, true, (79963/250000)⟩, ⟨138, true, (353407/1000000)⟩, ⟨359, true, (84767/250000)⟩, ⟨135, true, (450467/1000000)⟩, ⟨289, true, (173441/500000)⟩, ⟨268, true, (63111/200000)⟩, ⟨128, true, (392231/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [19, 107, 22, 108, 69], ⟨36, true, (139669/1000000)⟩⟩, ⟨.polynomial 83, [110, 5, 19, 100, 73], ⟨123, true, (83553/500000)⟩⟩, ⟨.polynomial 84, [111, 5, 18, 101, 74], ⟨239, true, (161849/1000000)⟩⟩, ⟨.polynomial 85, [25, 91, 20, 26, 76], ⟨358, true, (6597/50000)⟩⟩, ⟨.polynomial 8, [26, 89, 20, 91, 62], ⟨37, true, (67589/500000)⟩⟩, ⟨.polynomial 86, [27, 89, 56, 1, 70], ⟨345, true, (135473/1000000)⟩⟩, ⟨.polynomial 9, [28, 86, 55, 9, 66], ⟨59, true, (91051/500000)⟩⟩, ⟨.polynomial 10, [25, 87, 112, 11, 73], ⟨139, true, (29073/250000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (29073/250000)⟩, ⟨59, true, (91051/500000)⟩, ⟨345, true, (135473/1000000)⟩, ⟨37, true, (67589/500000)⟩, ⟨358, true, (6597/50000)⟩, ⟨239, true, (161849/1000000)⟩, ⟨123, true, (83553/500000)⟩, ⟨36, true, (139669/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [104, 45, 99, 91, 39], ⟨129, true, (12367/125000)⟩⟩, ⟨.polynomial 12, [26, 93, 22, 97, 68], ⟨48, true, (8751/62500)⟩⟩, ⟨.polynomial 88, [98, 91, 12, 94, 69], ⟨148, true, (49733/500000)⟩⟩, ⟨.polynomial 89, [102, 26, 48, 32, 2, 119, 79], ⟨269, true, (105141/1000000)⟩⟩, ⟨.polynomial 13, [10, 119, 103, 34, 41, 61, 89], ⟨136, true, (166063/1000000)⟩⟩, ⟨.polynomial 90, [109, 120, 104, 64, 22, 62, 90], ⟨146, true, (63983/250000)⟩⟩, ⟨.polynomial 91, [23, 7, 2, 65, 22, 121, 91], ⟨469, true, (51931/250000)⟩⟩, ⟨.polynomial 92, [106, 29, 40, 64, 65, 122, 92], ⟨167, true, (14813/125000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (14813/125000)⟩, ⟨469, true, (51931/250000)⟩, ⟨146, true, (63983/250000)⟩, ⟨136, true, (166063/1000000)⟩, ⟨269, true, (105141/1000000)⟩, ⟨148, true, (49733/500000)⟩, ⟨48, true, (8751/62500)⟩, ⟨129, true, (12367/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 93, [107, 29, 22, 65, 23, 123, 93], ⟨168, true, (241533/1000000)⟩⟩, ⟨.polynomial 94, [23, 10, 22, 124, 5, 30, 94], ⟨689, true, (4977/25000)⟩⟩, ⟨.polynomial 95, [118, 119, 113, 35, 116, 8, 93], ⟨347, true, (47883/500000)⟩⟩, ⟨.polynomial 19, [106, 30, 104, 32, 22, 120, 89], ⟨579, true, (191037/1000000)⟩⟩, ⟨.polynomial 96, [34, 114, 121, 30, 33, 115, 98], ⟨578, true, (156909/1000000)⟩⟩, ⟨.polynomial 23, [122, 29, 32, 116, 33, 115, 99], ⟨789, true, (151927/1000000)⟩⟩, ⟨.polynomial 24, [73, 113, 129, 118, 130, 115, 98], ⟨456, true, (248741/1000000)⟩⟩, ⟨.polynomial 26, [130, 73, 127, 116, 37, 114, 99], ⟨567, true, (84809/500000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (84809/500000)⟩, ⟨456, true, (248741/1000000)⟩, ⟨789, true, (151927/1000000)⟩, ⟨578, true, (156909/1000000)⟩, ⟨579, true, (191037/1000000)⟩, ⟨347, true, (47883/500000)⟩, ⟨689, true, (4977/25000)⟩, ⟨168, true, (241533/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨567, true, (84809/500000)⟩, ⟨456, true, (248741/1000000)⟩, ⟨789, true, (151927/1000000)⟩, ⟨578, true, (156909/1000000)⟩, ⟨579, true, (191037/1000000)⟩, ⟨347, true, (47883/500000)⟩, ⟨689, true, (4977/25000)⟩, ⟨168, true, (241533/1000000)⟩, ⟨167, true, (14813/125000)⟩, ⟨469, true, (51931/250000)⟩, ⟨146, true, (63983/250000)⟩, ⟨136, true, (166063/1000000)⟩, ⟨269, true, (105141/1000000)⟩, ⟨148, true, (49733/500000)⟩, ⟨48, true, (8751/62500)⟩, ⟨139, true, (29073/250000)⟩, ⟨345, true, (135473/1000000)⟩, ⟨37, true, (67589/500000)⟩, ⟨239, true, (161849/1000000)⟩, ⟨36, true, (139669/1000000)⟩, ⟨26, true, (3873/40000)⟩, ⟨368, true, (79963/250000)⟩, ⟨135, true, (450467/1000000)⟩, ⟨268, true, (63111/200000)⟩, ⟨246, true, (340847/1000000)⟩, ⟨245, true, (364259/1000000)⟩, ⟨79, true, (331513/1000000)⟩, ⟨58, true, (45313/100000)⟩, ⟨13, true, (187409/500000)⟩, ⟨28, true, (6751/20000)⟩, ⟨35, true, (139811/200000)⟩, ⟨267, true, (61941/500000)⟩, ⟨27, true, (3031/20000)⟩, ⟨378, true, (60987/500000)⟩, ⟨57, false, (117437/200000)⟩, ⟨236, true, (60987/500000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨157, true, (264467/1000000)⟩, ⟨479, true, (184613/1000000)⟩, ⟨179, true, (96759/1000000)⟩, ⟨478, true, (93503/1000000)⟩, ⟨369, true, (164701/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨25, true, (180421/500000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 23, 24, 25, 28, 30, 33, 34, 36, 37, 42, 44, 46, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 69, 71, 72, 73, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [30, 81, 22, 20, 44, 35, 61], ⟨256, true, (216153/1000000)⟩⟩, ⟨.polynomial 97, [41, 29, 90, 80, 15, 77, 49], ⟨47, true, (6431/50000)⟩⟩, ⟨.polynomial 98, [24, 91, 46, 35, 30, 5, 64], ⟨178, true, (76861/500000)⟩⟩, ⟨.polynomial 33, [100, 7, 90, 29, 48, 78, 65], ⟨279, true, (164081/1000000)⟩⟩, ⟨.polynomial 99, [36, 2, 88], ⟨24, true, (37317/100000)⟩⟩, ⟨.polynomial 35, [25, 100, 4], ⟨25, true, (202989/500000)⟩⟩, ⟨.polynomial 100, [26, 100, 87], ⟨12, true, (11313/40000)⟩⟩, ⟨.polynomial 101, [27, 97, 19], ⟨29, true, (147483/500000)⟩⟩]
def state18 : List Endpoint := [⟨29, true, (147483/500000)⟩, ⟨12, true, (11313/40000)⟩, ⟨25, true, (202989/500000)⟩, ⟨24, true, (37317/100000)⟩, ⟨279, true, (164081/1000000)⟩, ⟨178, true, (76861/500000)⟩, ⟨47, true, (6431/50000)⟩, ⟨256, true, (216153/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [25, 6, 13], ⟨34, true, (89891/250000)⟩⟩, ⟨.polynomial 38, [28, 99, 50], ⟨39, true, (39737/100000)⟩⟩, ⟨.polynomial 39, [27, 99, 43], ⟨38, true, (43769/125000)⟩⟩, ⟨.polynomial 40, [107, 106, 12], ⟨45, true, (434741/1000000)⟩⟩, ⟨.polynomial 41, [108, 106, 22], ⟨14, true, (110483/250000)⟩⟩, ⟨.polynomial 42, [109, 103, 22], ⟨49, true, (98431/250000)⟩⟩, ⟨.polynomial 43, [109, 106, 14], ⟨57, true, (177809/500000)⟩⟩, ⟨.polynomial 102, [109, 107, 23], ⟨17, true, (38063/125000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (38063/125000)⟩, ⟨57, true, (177809/500000)⟩, ⟨49, true, (98431/250000)⟩, ⟨14, true, (110483/250000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨38, true, (43769/125000)⟩, ⟨39, true, (39737/100000)⟩, ⟨34, true, (89891/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [110, 107, 23], ⟨18, true, (427533/1000000)⟩⟩, ⟨.polynomial 46, [108, 107, 23], ⟨89, true, (9627/25000)⟩⟩, ⟨.polynomial 48, [102, 14, 56], ⟨249, true, (220847/500000)⟩⟩, ⟨.polynomial 49, [101, 99, 22], ⟨258, true, (342909/1000000)⟩⟩, ⟨.polynomial 50, [100, 16, 22], ⟨289, true, (25563/62500)⟩⟩, ⟨.polynomial 51, [26, 96, 59], ⟨349, true, (373379/1000000)⟩⟩, ⟨.polynomial 52, [99, 97, 26], ⟨359, true, (377037/1000000)⟩⟩, ⟨.polynomial 104, [99, 56, 20], ⟨138, true, (46087/125000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (46087/125000)⟩, ⟨359, true, (377037/1000000)⟩, ⟨349, true, (373379/1000000)⟩, ⟨289, true, (25563/62500)⟩, ⟨258, true, (342909/1000000)⟩, ⟨249, true, (220847/500000)⟩, ⟨89, true, (9627/25000)⟩, ⟨18, true, (427533/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [8, 90], ⟨127, true, (175497/1000000)⟩⟩, ⟨.polynomial 57, [18], ⟨15, true, (11313/40000)⟩⟩, ⟨.polynomial 105, [42], ⟨135, false, (864527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [95, 111, 25, 59, 16, 112, 105], ⟨378, true, (127659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [95, 27, 123, 48, 42, 111, 102], ⟨468, true, (6733/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [95, 110, 123, 49, 59, 116, 51], ⟨356, true, (407441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [96, 111, 124, 50, 47, 116, 106], ⟨367, true, (2041/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [97, 112, 125, 51, 21, 49, 46], ⟨369, true, (186381/1000000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (186381/1000000)⟩, ⟨367, true, (2041/20000)⟩, ⟨356, true, (407441/1000000)⟩, ⟨468, true, (6733/62500)⟩, ⟨378, true, (127659/1000000)⟩, ⟨135, false, (864527/1000000)⟩, ⟨15, true, (11313/40000)⟩, ⟨127, true, (175497/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [98, 113, 126, 52, 18, 13, 105], ⟨469, true, (232351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [99, 114, 127, 53, 18, 115, 70], ⟨567, true, (93829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [100, 115, 128, 54, 61, 14, 105], ⟨568, true, (293213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [101, 116, 129, 55, 61, 31, 74], ⟨679, true, (80789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [102, 117, 130, 56, 18, 15, 105], ⟨689, true, (223483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [102, 117, 126, 69, 25, 62, 111], ⟨457, true, (38871/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [103, 118, 127, 70, 134, 62, 9], ⟨467, true, (34487/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [101, 9, 134, 58, 53, 117, 113], ⟨468, true, (22971/200000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (22971/200000)⟩, ⟨467, true, (34487/250000)⟩, ⟨457, true, (38871/200000)⟩, ⟨689, true, (223483/1000000)⟩, ⟨679, true, (80789/500000)⟩, ⟨568, true, (293213/1000000)⟩, ⟨567, true, (93829/500000)⟩, ⟨469, true, (232351/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨468, true, (22971/200000)⟩, ⟨467, true, (34487/250000)⟩, ⟨457, true, (38871/200000)⟩, ⟨689, true, (223483/1000000)⟩, ⟨679, true, (80789/500000)⟩, ⟨568, true, (293213/1000000)⟩, ⟨567, true, (93829/500000)⟩, ⟨469, true, (232351/1000000)⟩, ⟨369, true, (186381/1000000)⟩, ⟨367, true, (2041/20000)⟩, ⟨356, true, (407441/1000000)⟩, ⟨378, true, (127659/1000000)⟩, ⟨135, false, (864527/1000000)⟩, ⟨15, true, (11313/40000)⟩, ⟨127, true, (175497/1000000)⟩, ⟨138, true, (46087/125000)⟩, ⟨359, true, (377037/1000000)⟩, ⟨349, true, (373379/1000000)⟩, ⟨289, true, (25563/62500)⟩, ⟨18, true, (427533/1000000)⟩, ⟨57, true, (177809/500000)⟩, ⟨49, true, (98431/250000)⟩, ⟨14, true, (110483/250000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨34, true, (89891/250000)⟩, ⟨29, true, (147483/500000)⟩, ⟨25, true, (202989/500000)⟩, ⟨24, true, (37317/100000)⟩, ⟨279, true, (164081/1000000)⟩, ⟨47, true, (6431/50000)⟩, ⟨256, true, (216153/1000000)⟩, ⟨456, true, (248741/1000000)⟩, ⟨789, true, (151927/1000000)⟩, ⟨578, true, (156909/1000000)⟩, ⟨347, true, (47883/500000)⟩, ⟨146, true, (63983/250000)⟩, ⟨136, true, (166063/1000000)⟩, ⟨269, true, (105141/1000000)⟩, ⟨148, true, (49733/500000)⟩, ⟨48, true, (8751/62500)⟩, ⟨139, true, (29073/250000)⟩, ⟨345, true, (135473/1000000)⟩, ⟨37, true, (67589/500000)⟩, ⟨36, true, (139669/1000000)⟩, ⟨368, true, (79963/250000)⟩, ⟨135, true, (450467/1000000)⟩, ⟨268, true, (63111/200000)⟩, ⟨28, true, (6751/20000)⟩, ⟨35, true, (139811/200000)⟩, ⟨267, true, (61941/500000)⟩, ⟨57, false, (117437/200000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 28, 31, 32, 34, 35, 36, 38, 39, 41, 42, 43, 45, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 69, 70, 71, 74, 76, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 10, 102, 43, 101, 40, 78], ⟨169, true, (95471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 86, 21, 43, 40, 87, 83], ⟨478, true, (24497/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 87, 22, 44, 103, 42, 80], ⟨179, true, (2049/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [71, 14, 100, 45, 25, 90, 41], ⟨147, true, (115449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [72, 15, 101, 46, 25, 21, 84], ⟨479, true, (51437/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [73, 16, 102, 47, 18, 50, 84], ⟨157, true, (134043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 1,8, true⟩, [74, 17, 103, 48, 25, 21], ⟨178, true, (77713/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [74, 38, 109, 110, 34, 33], ⟨26, true, (21003/200000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (21003/200000)⟩, ⟨178, true, (77713/500000)⟩, ⟨157, true, (134043/500000)⟩, ⟨479, true, (51437/250000)⟩, ⟨147, true, (115449/500000)⟩, ⟨179, true, (2049/20000)⟩, ⟨478, true, (24497/250000)⟩, ⟨169, true, (95471/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [75, 39, 110, 111, 32, 56], ⟨36, true, (142683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [76, 40, 111, 112, 31, 22], ⟨16, true, (24421/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [77, 41, 112, 113, 80, 51], ⟨356, false, (621963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [78, 42, 113, 114, 108, 9, 44], ⟨678, true, (51143/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [62, 18, 112, 114, 116, 107, 106], ⟨236, true, (122459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [75, 9, 27, 105, 88, 80, 26], ⟨57, false, (586779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [66, 15, 63, 106, 90, 117], ⟨47, false, (84969/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [67, 16, 64, 107, 108, 101, 59], ⟨378, true, (64169/500000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (64169/500000)⟩, ⟨47, false, (84969/200000)⟩, ⟨57, false, (586779/1000000)⟩, ⟨236, true, (122459/1000000)⟩, ⟨678, true, (51143/500000)⟩, ⟨356, false, (621963/1000000)⟩, ⟨16, true, (24421/250000)⟩, ⟨36, true, (142683/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 11, 99, 50, 52, 51, 15], ⟨167, true, (65553/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [6, 23, 26, 102, 65, 8], ⟨37, true, (136033/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [73, 50, 101, 2, 122, 65, 43], ⟨27, true, (81763/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [74, 51, 102, 3, 6, 65, 56], ⟨267, true, (68657/500000)⟩⟩, ⟨.polynomial 59, [43, 90], ⟨345, true, (34867/250000)⟩⟩, ⟨.polynomial 60, [121, 30], ⟨35, true, (7019/10000)⟩⟩, ⟨.polynomial 61, [3, 51, 114], ⟨24, true, (192573/500000)⟩⟩, ⟨.polynomial 106, [15, 125, 53], ⟨25, true, (51771/125000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (51771/125000)⟩, ⟨24, true, (192573/500000)⟩, ⟨35, true, (7019/10000)⟩, ⟨345, true, (34867/250000)⟩, ⟨267, true, (68657/500000)⟩, ⟨27, true, (81763/500000)⟩, ⟨37, true, (136033/1000000)⟩, ⟨167, true, (65553/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [16, 14, 113], ⟨12, true, (295699/1000000)⟩⟩, ⟨.polynomial 62, [6, 122, 113], ⟨28, true, (174763/500000)⟩⟩, ⟨.polynomial 63, [8, 55, 60], ⟨34, true, (360419/1000000)⟩⟩, ⟨.polynomial 64, [18, 17, 63], ⟨13, true, (40643/100000)⟩⟩, ⟨.polynomial 65, [10, 125, 12], ⟨38, true, (357371/1000000)⟩⟩, ⟨.polynomial 66, [20, 127, 37], ⟨39, true, (26379/62500)⟩⟩, ⟨.polynomial 107, [133, 20, 65], ⟨14, true, (55827/125000)⟩⟩, ⟨.polynomial 67, [134, 129, 38], ⟨49, true, (418351/1000000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (418351/1000000)⟩, ⟨14, true, (55827/125000)⟩, ⟨39, true, (26379/62500)⟩, ⟨38, true, (357371/1000000)⟩, ⟨13, true, (40643/100000)⟩, ⟨34, true, (360419/1000000)⟩, ⟨28, true, (174763/500000)⟩, ⟨12, true, (295699/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨49, true, (418351/1000000)⟩, ⟨14, true, (55827/125000)⟩, ⟨39, true, (26379/62500)⟩, ⟨38, true, (357371/1000000)⟩, ⟨13, true, (40643/100000)⟩, ⟨34, true, (360419/1000000)⟩, ⟨28, true, (174763/500000)⟩, ⟨12, true, (295699/1000000)⟩, ⟨25, true, (51771/125000)⟩, ⟨24, true, (192573/500000)⟩, ⟨35, true, (7019/10000)⟩, ⟨345, true, (34867/250000)⟩, ⟨267, true, (68657/500000)⟩, ⟨27, true, (81763/500000)⟩, ⟨167, true, (65553/500000)⟩, ⟨378, true, (64169/500000)⟩, ⟨47, false, (84969/200000)⟩, ⟨57, false, (586779/1000000)⟩, ⟨236, true, (122459/1000000)⟩, ⟨678, true, (51143/500000)⟩, ⟨178, true, (77713/500000)⟩, ⟨157, true, (134043/500000)⟩, ⟨479, true, (51437/250000)⟩, ⟨147, true, (115449/500000)⟩, ⟨179, true, (2049/20000)⟩, ⟨478, true, (24497/250000)⟩, ⟨169, true, (95471/1000000)⟩, ⟨468, true, (22971/200000)⟩, ⟨467, true, (34487/250000)⟩, ⟨457, true, (38871/200000)⟩, ⟨689, true, (223483/1000000)⟩, ⟨679, true, (80789/500000)⟩, ⟨568, true, (293213/1000000)⟩, ⟨567, true, (93829/500000)⟩, ⟨369, true, (186381/1000000)⟩, ⟨367, true, (2041/20000)⟩, ⟨135, false, (864527/1000000)⟩, ⟨15, true, (11313/40000)⟩, ⟨127, true, (175497/1000000)⟩, ⟨359, true, (377037/1000000)⟩, ⟨289, true, (25563/62500)⟩, ⟨45, true, (434741/1000000)⟩, ⟨279, true, (164081/1000000)⟩, ⟨256, true, (216153/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 44, 45, 46, 48, 50, 55, 60, 62, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 68, [94, 92, 33], ⟨57, true, (186829/500000)⟩⟩, ⟨.polynomial 69, [95, 92, 33], ⟨58, true, (479213/1000000)⟩⟩, ⟨.polynomial 70, [94, 92, 33], ⟨79, true, (173789/500000)⟩⟩, ⟨.polynomial 71, [94, 93, 33], ⟨89, true, (409483/1000000)⟩⟩, ⟨.polynomial 72, [88, 86, 33], ⟨245, true, (76071/200000)⟩⟩, ⟨.polynomial 108, [89, 43, 28], ⟨124, true, (99879/200000)⟩⟩, ⟨.polynomial 73, [90, 18, 34], ⟨246, true, (184131/500000)⟩⟩, ⟨.polynomial 74, [91, 49, 29], ⟨249, true, (462829/1000000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (462829/1000000)⟩, ⟨246, true, (184131/500000)⟩, ⟨124, true, (99879/200000)⟩, ⟨245, true, (76071/200000)⟩, ⟨89, true, (409483/1000000)⟩, ⟨79, true, (173789/500000)⟩, ⟨58, true, (479213/1000000)⟩, ⟨57, true, (186829/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [46, 88, 28], ⟨128, true, (423923/1000000)⟩⟩, ⟨.polynomial 76, [21, 89, 28], ⟨268, true, (1663/5000)⟩⟩, ⟨.polynomial 78, [87, 86, 31], ⟨135, true, (227043/500000)⟩⟩, ⟨.polynomial 80, [87, 26, 31], ⟨138, true, (94191/250000)⟩⟩, ⟨.polynomial 81, [47, 27, 31], ⟨368, true, (166337/500000)⟩⟩, ⟨.polynomial 4, [18, 107, 23, 108, 72], ⟨36, true, (71591/500000)⟩⟩, ⟨.polynomial 109, [15, 108, 109, 51, 73], ⟨16, true, (19663/200000)⟩⟩, ⟨.polynomial 83, [111, 4, 19, 102, 77], ⟨123, true, (11097/62500)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (11097/62500)⟩, ⟨16, true, (19663/200000)⟩, ⟨36, true, (71591/500000)⟩, ⟨368, true, (166337/500000)⟩, ⟨138, true, (94191/250000)⟩, ⟨135, true, (227043/500000)⟩, ⟨268, true, (1663/5000)⟩, ⟨128, true, (423923/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 84, [112, 55, 18, 103, 78], ⟨239, true, (87177/500000)⟩⟩, ⟨.polynomial 85, [27, 95, 20, 28, 80], ⟨358, true, (137781/1000000)⟩⟩, ⟨.polynomial 8, [28, 93, 20, 95, 68], ⟨37, true, (69409/500000)⟩⟩, ⟨.polynomial 110, [27, 8, 56, 106, 81], ⟨125, true, (60919/200000)⟩⟩, ⟨.polynomial 86, [30, 94, 61, 2, 75], ⟨345, true, (71407/500000)⟩⟩, ⟨.polynomial 9, [31, 91, 58, 60, 57], ⟨59, true, (198851/1000000)⟩⟩, ⟨.polynomial 10, [26, 92, 115, 11, 78], ⟨139, true, (15157/125000)⟩⟩, ⟨.polynomial 87, [17, 49, 104, 96, 67], ⟨129, true, (52803/500000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (52803/500000)⟩, ⟨139, true, (15157/125000)⟩, ⟨59, true, (198851/1000000)⟩, ⟨345, true, (71407/500000)⟩, ⟨125, true, (60919/200000)⟩, ⟨37, true, (69409/500000)⟩, ⟨358, true, (137781/1000000)⟩, ⟨239, true, (87177/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 111, [119, 67, 118, 17, 71], ⟨26, true, (53919/500000)⟩⟩, ⟨.polynomial 12, [28, 99, 23, 103, 76], ⟨48, true, (29309/200000)⟩⟩, ⟨.polynomial 88, [104, 97, 14, 100, 77], ⟨148, true, (51779/500000)⟩⟩, ⟨.polynomial 89, [108, 27, 53, 36, 3, 122, 85], ⟨269, true, (22709/200000)⟩⟩, ⟨.polynomial 13, [12, 122, 109, 38, 46, 65, 95], ⟨136, true, (168729/1000000)⟩⟩, ⟨.polynomial 90, [23, 123, 110, 70, 22, 66, 96], ⟨146, true, (69213/250000)⟩⟩, ⟨.polynomial 91, [23, 8, 2, 71, 22, 124, 97], ⟨469, true, (4801/20000)⟩⟩, ⟨.polynomial 93, [112, 29, 21, 68, 22, 125, 98], ⟨168, true, (32257/125000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (32257/125000)⟩, ⟨469, true, (4801/20000)⟩, ⟨146, true, (69213/250000)⟩, ⟨136, true, (168729/1000000)⟩, ⟨269, true, (22709/200000)⟩, ⟨148, true, (51779/500000)⟩, ⟨48, true, (29309/200000)⟩, ⟨26, true, (53919/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [22, 10, 72, 126, 4, 30, 99], ⟨689, true, (229837/1000000)⟩⟩, ⟨.polynomial 112, [12, 122, 107, 14, 111, 32, 49], ⟨358, true, (28689/200000)⟩⟩, ⟨.polynomial 95, [122, 123, 118, 37, 120, 8, 99], ⟨347, true, (12337/125000)⟩⟩, ⟨.polynomial 19, [112, 31, 110, 33, 74, 124, 95], ⟨579, true, (51469/250000)⟩⟩, ⟨.polynomial 23, [125, 28, 32, 120, 33, 119, 104], ⟨789, true, (164419/1000000)⟩⟩, ⟨.polynomial 24, [78, 118, 131, 31, 132, 17, 103], ⟨456, true, (132903/500000)⟩⟩, ⟨.polynomial 28, [48, 119, 27, 13, 75, 56, 99], ⟨256, true, (225577/1000000)⟩⟩, ⟨.polynomial 97, [64, 43, 128, 118, 13, 115, 88], ⟨47, true, (5457/40000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (5457/40000)⟩, ⟨256, true, (225577/1000000)⟩, ⟨456, true, (132903/500000)⟩, ⟨789, true, (164419/1000000)⟩, ⟨579, true, (51469/250000)⟩, ⟨347, true, (12337/125000)⟩, ⟨358, true, (28689/200000)⟩, ⟨689, true, (229837/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨47, true, (5457/40000)⟩, ⟨256, true, (225577/1000000)⟩, ⟨456, true, (132903/500000)⟩, ⟨789, true, (164419/1000000)⟩, ⟨579, true, (51469/250000)⟩, ⟨347, true, (12337/125000)⟩, ⟨358, true, (28689/200000)⟩, ⟨689, true, (229837/1000000)⟩, ⟨168, true, (32257/125000)⟩, ⟨469, true, (4801/20000)⟩, ⟨146, true, (69213/250000)⟩, ⟨136, true, (168729/1000000)⟩, ⟨269, true, (22709/200000)⟩, ⟨148, true, (51779/500000)⟩, ⟨48, true, (29309/200000)⟩, ⟨26, true, (53919/500000)⟩, ⟨139, true, (15157/125000)⟩, ⟨345, true, (71407/500000)⟩, ⟨37, true, (69409/500000)⟩, ⟨239, true, (87177/500000)⟩, ⟨16, true, (19663/200000)⟩, ⟨36, true, (71591/500000)⟩, ⟨368, true, (166337/500000)⟩, ⟨135, true, (227043/500000)⟩, ⟨268, true, (1663/5000)⟩, ⟨246, true, (184131/500000)⟩, ⟨124, true, (99879/200000)⟩, ⟨245, true, (76071/200000)⟩, ⟨79, true, (173789/500000)⟩, ⟨58, true, (479213/1000000)⟩, ⟨57, true, (186829/500000)⟩, ⟨14, true, (55827/125000)⟩, ⟨28, true, (174763/500000)⟩, ⟨12, true, (295699/1000000)⟩, ⟨25, true, (51771/125000)⟩, ⟨35, true, (7019/10000)⟩, ⟨267, true, (68657/500000)⟩, ⟨27, true, (81763/500000)⟩, ⟨167, true, (65553/500000)⟩, ⟨378, true, (64169/500000)⟩, ⟨57, false, (586779/1000000)⟩, ⟨157, true, (134043/500000)⟩, ⟨479, true, (51437/250000)⟩, ⟨179, true, (2049/20000)⟩, ⟨478, true, (24497/250000)⟩, ⟨468, true, (22971/200000)⟩, ⟨369, true, (186381/1000000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 26, 27, 29, 30, 33, 34, 35, 37, 38, 39, 41, 46, 47, 48, 50, 52, 53, 54, 55, 57, 61, 62, 64, 65, 67, 74, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 113, [27, 91, 47, 83, 34, 44, 71], ⟨578, true, (168677/1000000)⟩⟩, ⟨.polynomial 114, [27, 92, 32, 84, 34, 45, 72], ⟨178, true, (84749/500000)⟩⟩, ⟨.polynomial 33, [100, 6, 92, 30, 36, 80, 68], ⟨279, true, (44107/250000)⟩⟩, ⟨.polynomial 99, [40, 3, 90], ⟨24, true, (392951/1000000)⟩⟩, ⟨.polynomial 35, [19, 100, 5], ⟨25, true, (85283/200000)⟩⟩, ⟨.polynomial 100, [20, 25, 89], ⟨12, true, (299153/1000000)⟩⟩, ⟨.polynomial 101, [21, 98, 18], ⟨29, true, (314383/1000000)⟩⟩, ⟨.polynomial 37, [25, 7, 12], ⟨34, true, (373939/1000000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (373939/1000000)⟩, ⟨29, true, (314383/1000000)⟩, ⟨12, true, (299153/1000000)⟩, ⟨25, true, (85283/200000)⟩, ⟨24, true, (392951/1000000)⟩, ⟨279, true, (44107/250000)⟩, ⟨178, true, (84749/500000)⟩, ⟨578, true, (168677/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [29, 100, 54], ⟨39, true, (422563/1000000)⟩⟩, ⟨.polynomial 39, [27, 100, 48], ⟨38, true, (90039/250000)⟩⟩, ⟨.polynomial 40, [107, 106, 12], ⟨45, true, (225903/500000)⟩⟩, ⟨.polynomial 41, [108, 31, 21], ⟨14, true, (468167/1000000)⟩⟩, ⟨.polynomial 42, [109, 104, 21], ⟨49, true, (8521/20000)⟩⟩, ⟨.polynomial 102, [33, 107, 51], ⟨17, true, (322421/1000000)⟩⟩, ⟨.polynomial 46, [107, 106, 21], ⟨89, true, (415837/1000000)⟩⟩, ⟨.polynomial 48, [102, 12, 57], ⟨249, true, (59397/125000)⟩⟩]
def state33 : List Endpoint := [⟨249, true, (59397/125000)⟩, ⟨89, true, (415837/1000000)⟩, ⟨17, true, (322421/1000000)⟩, ⟨49, true, (8521/20000)⟩, ⟨14, true, (468167/1000000)⟩, ⟨45, true, (225903/500000)⟩, ⟨38, true, (90039/250000)⟩, ⟨39, true, (422563/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [101, 99, 15], ⟨258, true, (354677/1000000)⟩⟩, ⟨.polynomial 50, [100, 14, 20], ⟨289, true, (433847/1000000)⟩⟩, ⟨.polynomial 51, [23, 96, 60], ⟨349, true, (99361/250000)⟩⟩, ⟨.polynomial 52, [99, 97, 23], ⟨359, true, (97969/250000)⟩⟩, ⟨.polynomial 55, [6, 89], ⟨127, true, (185823/1000000)⟩⟩, ⟨.polynomial 115, [23, 69], ⟨145, true, (63611/500000)⟩⟩, ⟨.polynomial 57, [16], ⟨15, true, (299153/1000000)⟩⟩, ⟨.polynomial 105, [40], ⟨135, false, (428593/500000)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (428593/500000)⟩, ⟨15, true, (299153/1000000)⟩, ⟨145, true, (63611/500000)⟩, ⟨127, true, (185823/1000000)⟩, ⟨359, true, (97969/250000)⟩, ⟨349, true, (99361/250000)⟩, ⟨289, true, (433847/1000000)⟩, ⟨258, true, (354677/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [95, 111, 24, 61, 14, 112, 105], ⟨378, true, (129007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [94, 109, 45, 40, 60, 115, 48], ⟨356, true, (413309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [95, 110, 46, 41, 44, 115, 105], ⟨367, true, (102831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [96, 111, 47, 42, 18, 46, 43], ⟨369, true, (39591/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [97, 112, 48, 43, 15, 12, 104], ⟨469, true, (251159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [98, 113, 49, 44, 59, 114, 70], ⟨567, true, (196787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [99, 114, 50, 45, 59, 13, 104], ⟨568, true, (60611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [100, 115, 51, 46, 59, 28, 74], ⟨679, true, (17183/100000)⟩⟩]
def state35 : List Endpoint := [⟨679, true, (17183/100000)⟩, ⟨568, true, (60611/200000)⟩, ⟨567, true, (196787/1000000)⟩, ⟨469, true, (251159/1000000)⟩, ⟨369, true, (39591/200000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨356, true, (413309/1000000)⟩, ⟨378, true, (129007/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [101, 116, 52, 47, 17, 14, 104], ⟨689, true, (29949/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [101, 116, 124, 70, 22, 60, 110], ⟨457, true, (99919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [102, 117, 125, 71, 131, 59, 79], ⟨467, true, (72433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [101, 9, 131, 56, 49, 116, 112], ⟨468, true, (118249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [102, 10, 132, 57, 131, 52, 109], ⟨169, true, (47999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [103, 117, 67, 55, 51, 118, 114], ⟨478, true, (98681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [104, 118, 68, 56, 133, 54, 111], ⟨179, true, (21009/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [103, 14, 130, 57, 27, 121, 52], ⟨147, true, (3752/15625)⟩⟩]
def state36 : List Endpoint := [⟨147, true, (3752/15625)⟩, ⟨179, true, (21009/200000)⟩, ⟨478, true, (98681/1000000)⟩, ⟨169, true, (47999/500000)⟩, ⟨468, true, (118249/1000000)⟩, ⟨467, true, (72433/500000)⟩, ⟨457, true, (99919/500000)⟩, ⟨689, true, (29949/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨147, true, (3752/15625)⟩, ⟨179, true, (21009/200000)⟩, ⟨478, true, (98681/1000000)⟩, ⟨169, true, (47999/500000)⟩, ⟨468, true, (118249/1000000)⟩, ⟨467, true, (72433/500000)⟩, ⟨457, true, (99919/500000)⟩, ⟨689, true, (29949/125000)⟩, ⟨679, true, (17183/100000)⟩, ⟨568, true, (60611/200000)⟩, ⟨567, true, (196787/1000000)⟩, ⟨469, true, (251159/1000000)⟩, ⟨369, true, (39591/200000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨378, true, (129007/1000000)⟩, ⟨135, false, (428593/500000)⟩, ⟨15, true, (299153/1000000)⟩, ⟨145, true, (63611/500000)⟩, ⟨127, true, (185823/1000000)⟩, ⟨359, true, (97969/250000)⟩, ⟨349, true, (99361/250000)⟩, ⟨289, true, (433847/1000000)⟩, ⟨49, true, (8521/20000)⟩, ⟨14, true, (468167/1000000)⟩, ⟨45, true, (225903/500000)⟩, ⟨39, true, (422563/1000000)⟩, ⟨34, true, (373939/1000000)⟩, ⟨29, true, (314383/1000000)⟩, ⟨25, true, (85283/200000)⟩, ⟨24, true, (392951/1000000)⟩, ⟨279, true, (44107/250000)⟩, ⟨178, true, (84749/500000)⟩, ⟨578, true, (168677/1000000)⟩, ⟨47, true, (5457/40000)⟩, ⟨256, true, (225577/1000000)⟩, ⟨456, true, (132903/500000)⟩, ⟨789, true, (164419/1000000)⟩, ⟨579, true, (51469/250000)⟩, ⟨347, true, (12337/125000)⟩, ⟨358, true, (28689/200000)⟩, ⟨168, true, (32257/125000)⟩, ⟨146, true, (69213/250000)⟩, ⟨136, true, (168729/1000000)⟩, ⟨269, true, (22709/200000)⟩, ⟨37, true, (69409/500000)⟩, ⟨368, true, (166337/500000)⟩, ⟨135, true, (227043/500000)⟩, ⟨268, true, (1663/5000)⟩, ⟨28, true, (174763/500000)⟩, ⟨35, true, (7019/10000)⟩, ⟨267, true, (68657/500000)⟩, ⟨57, false, (586779/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 52, 58, 62, 63, 64, 72, 75, 76, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [67, 14, 93, 44, 22, 20, 77], ⟨479, true, (43533/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [68, 15, 94, 45, 17, 47, 77], ⟨157, true, (6813/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [68, 37, 100, 101, 31, 30], ⟨26, true, (27609/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [69, 38, 101, 102, 29, 52], ⟨36, true, (36251/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [70, 39, 102, 103, 27, 20], ⟨16, true, (103421/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [71, 40, 103, 104, 70, 22], ⟨146, false, (266431/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [72, 41, 104, 105, 99, 8, 38], ⟨678, true, (20793/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [58, 17, 103, 105, 107, 99, 98], ⟨236, true, (122479/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (122479/1000000)⟩, ⟨678, true, (20793/200000)⟩, ⟨146, false, (266431/500000)⟩, ⟨16, true, (103421/1000000)⟩, ⟨36, true, (36251/250000)⟩, ⟨26, true, (27609/250000)⟩, ⟨157, true, (6813/25000)⟩, ⟨479, true, (43533/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [69, 8, 26, 97, 81, 74, 24], ⟨57, false, (585047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [61, 14, 59, 98, 83, 108], ⟨47, false, (409321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [62, 15, 60, 99, 100, 93, 55], ⟨378, true, (4073/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,3, false⟩, [68, 48, 91, 93, 60, 36], ⟨37, true, (434/3125)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [67, 48, 92, 1, 112, 60, 39], ⟨27, true, (10587/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [68, 49, 93, 2, 5, 60, 56], ⟨267, true, (72599/500000)⟩⟩, ⟨.polynomial 60, [110, 27], ⟨35, true, (702681/1000000)⟩⟩, ⟨.polynomial 61, [2, 48, 104], ⟨24, true, (398817/1000000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (398817/1000000)⟩, ⟨35, true, (702681/1000000)⟩, ⟨267, true, (72599/500000)⟩, ⟨27, true, (10587/62500)⟩, ⟨37, true, (434/3125)⟩, ⟨378, true, (4073/31250)⟩, ⟨47, false, (409321/1000000)⟩, ⟨57, false, (585047/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 106, [13, 114, 50], ⟨25, true, (429013/1000000)⟩⟩, ⟨.polynomial 0, [14, 12, 103], ⟨12, true, (306857/1000000)⟩⟩, ⟨.polynomial 62, [5, 111, 103], ⟨28, true, (5553/15625)⟩⟩, ⟨.polynomial 63, [7, 52, 57], ⟨34, true, (374001/1000000)⟩⟩, ⟨.polynomial 64, [16, 15, 62], ⟨13, true, (208577/500000)⟩⟩, ⟨.polynomial 65, [9, 114, 10], ⟨38, true, (45277/125000)⟩⟩, ⟨.polynomial 66, [18, 116, 34], ⟨39, true, (435959/1000000)⟩⟩, ⟨.polynomial 107, [122, 18, 64], ⟨14, true, (473273/1000000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (473273/1000000)⟩, ⟨39, true, (435959/1000000)⟩, ⟨38, true, (45277/125000)⟩, ⟨13, true, (208577/500000)⟩, ⟨34, true, (374001/1000000)⟩, ⟨28, true, (5553/15625)⟩, ⟨12, true, (306857/1000000)⟩, ⟨25, true, (429013/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [123, 118, 35], ⟨49, true, (437159/1000000)⟩⟩, ⟨.polynomial 68, [123, 121, 35], ⟨57, true, (382787/1000000)⟩⟩, ⟨.polynomial 69, [124, 121, 35], ⟨58, true, (97811/200000)⟩⟩, ⟨.polynomial 116, [22, 122, 67], ⟨18, true, (454477/1000000)⟩⟩, ⟨.polynomial 70, [124, 122, 36], ⟨79, true, (35783/100000)⟩⟩, ⟨.polynomial 71, [124, 123, 36], ⟨89, true, (53199/125000)⟩⟩, ⟨.polynomial 72, [119, 117, 36], ⟨245, true, (192919/500000)⟩⟩, ⟨.polynomial 108, [120, 49, 31], ⟨124, true, (518951/1000000)⟩⟩]
def state40 : List Endpoint := [⟨124, true, (518951/1000000)⟩, ⟨245, true, (192919/500000)⟩, ⟨89, true, (53199/125000)⟩, ⟨79, true, (35783/100000)⟩, ⟨18, true, (454477/1000000)⟩, ⟨58, true, (97811/200000)⟩, ⟨57, true, (382787/1000000)⟩, ⟨49, true, (437159/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨124, true, (518951/1000000)⟩, ⟨245, true, (192919/500000)⟩, ⟨89, true, (53199/125000)⟩, ⟨79, true, (35783/100000)⟩, ⟨18, true, (454477/1000000)⟩, ⟨58, true, (97811/200000)⟩, ⟨57, true, (382787/1000000)⟩, ⟨49, true, (437159/1000000)⟩, ⟨14, true, (473273/1000000)⟩, ⟨39, true, (435959/1000000)⟩, ⟨38, true, (45277/125000)⟩, ⟨13, true, (208577/500000)⟩, ⟨34, true, (374001/1000000)⟩, ⟨28, true, (5553/15625)⟩, ⟨12, true, (306857/1000000)⟩, ⟨25, true, (429013/1000000)⟩, ⟨24, true, (398817/1000000)⟩, ⟨35, true, (702681/1000000)⟩, ⟨267, true, (72599/500000)⟩, ⟨27, true, (10587/62500)⟩, ⟨378, true, (4073/31250)⟩, ⟨47, false, (409321/1000000)⟩, ⟨57, false, (585047/1000000)⟩, ⟨236, true, (122479/1000000)⟩, ⟨678, true, (20793/200000)⟩, ⟨146, false, (266431/500000)⟩, ⟨157, true, (6813/25000)⟩, ⟨479, true, (43533/200000)⟩, ⟨179, true, (21009/200000)⟩, ⟨478, true, (98681/1000000)⟩, ⟨169, true, (47999/500000)⟩, ⟨468, true, (118249/1000000)⟩, ⟨467, true, (72433/500000)⟩, ⟨369, true, (39591/200000)⟩, ⟨367, true, (102831/1000000)⟩, ⟨135, false, (428593/500000)⟩, ⟨15, true, (299153/1000000)⟩, ⟨127, true, (185823/1000000)⟩, ⟨359, true, (97969/250000)⟩, ⟨289, true, (433847/1000000)⟩, ⟨45, true, (225903/500000)⟩, ⟨279, true, (44107/250000)⟩, ⟨178, true, (84749/500000)⟩, ⟨256, true, (225577/1000000)⟩, ⟨358, true, (28689/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 30, 31, 33, 34, 35, 36, 37, 44, 45, 47, 48, 50, 51, 53, 56, 62, 63, 66, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 73, [82, 18, 32], ⟨246, true, (47883/125000)⟩⟩, ⟨.polynomial 74, [83, 42, 28], ⟨249, true, (487093/1000000)⟩⟩, ⟨.polynomial 75, [39, 80, 44], ⟨128, true, (448321/1000000)⟩⟩, ⟨.polynomial 76, [21, 81, 27], ⟨268, true, (342163/1000000)⟩⟩, ⟨.polynomial 78, [79, 78, 30], ⟨135, true, (11463/25000)⟩⟩, ⟨.polynomial 80, [79, 25, 47], ⟨138, true, (196417/500000)⟩⟩, ⟨.polynomial 81, [40, 26, 30], ⟨368, true, (84283/250000)⟩⟩, ⟨.polynomial 4, [19, 98, 24, 99, 66], ⟨36, true, (72559/500000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (72559/500000)⟩, ⟨368, true, (84283/250000)⟩, ⟨138, true, (196417/500000)⟩, ⟨135, true, (11463/25000)⟩, ⟨268, true, (342163/1000000)⟩, ⟨128, true, (448321/1000000)⟩, ⟨249, true, (487093/1000000)⟩, ⟨246, true, (47883/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 109, [16, 99, 100, 44, 67], ⟨16, true, (104109/1000000)⟩⟩, ⟨.polynomial 83, [102, 4, 20, 94, 71], ⟨123, true, (45359/250000)⟩⟩, ⟨.polynomial 84, [103, 48, 19, 95, 72], ⟨239, true, (180351/1000000)⟩⟩, ⟨.polynomial 8, [28, 84, 20, 86, 61], ⟨37, true, (140631/1000000)⟩⟩, ⟨.polynomial 110, [27, 7, 48, 97, 74], ⟨125, true, (319653/1000000)⟩⟩, ⟨.polynomial 86, [30, 85, 53, 57, 68], ⟨345, true, (148499/1000000)⟩⟩, ⟨.polynomial 9, [31, 82, 50, 52, 49], ⟨59, true, (212999/1000000)⟩⟩, ⟨.polynomial 10, [26, 83, 105, 10, 71], ⟨139, true, (1928/15625)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (1928/15625)⟩, ⟨59, true, (212999/1000000)⟩, ⟨345, true, (148499/1000000)⟩, ⟨125, true, (319653/1000000)⟩, ⟨37, true, (140631/1000000)⟩, ⟨239, true, (180351/1000000)⟩, ⟨123, true, (45359/250000)⟩, ⟨16, true, (104109/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 117, [20, 84, 106, 85, 72], ⟨189, true, (18851/200000)⟩⟩, ⟨.polynomial 87, [17, 47, 96, 88, 42], ⟨129, true, (109723/1000000)⟩⟩, ⟨.polynomial 111, [110, 61, 109, 17, 65], ⟨26, true, (28077/250000)⟩⟩, ⟨.polynomial 12, [29, 91, 24, 95, 70], ⟨48, true, (149117/1000000)⟩⟩, ⟨.polynomial 88, [96, 89, 14, 92, 71], ⟨148, true, (106373/1000000)⟩⟩, ⟨.polynomial 89, [100, 28, 51, 37, 3, 113, 79], ⟨269, true, (118389/1000000)⟩⟩, ⟨.polynomial 13, [12, 113, 101, 39, 45, 58, 88], ⟨136, true, (21533/125000)⟩⟩, ⟨.polynomial 90, [23, 114, 102, 63, 22, 59, 89], ⟨146, true, (7423/25000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (7423/25000)⟩, ⟨136, true, (21533/125000)⟩, ⟨269, true, (118389/1000000)⟩, ⟨148, true, (106373/1000000)⟩, ⟨48, true, (149117/1000000)⟩, ⟨26, true, (28077/250000)⟩, ⟨129, true, (109723/1000000)⟩, ⟨189, true, (18851/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 91, [23, 9, 2, 64, 22, 115, 90], ⟨469, true, (261421/1000000)⟩⟩, ⟨.polynomial 92, [104, 31, 43, 61, 62, 116, 91], ⟨167, true, (13959/100000)⟩⟩, ⟨.polynomial 93, [105, 31, 22, 62, 23, 117, 92], ⟨168, true, (4292/15625)⟩⟩, ⟨.polynomial 94, [23, 12, 66, 118, 5, 32, 93], ⟨689, true, (248009/1000000)⟩⟩, ⟨.polynomial 112, [14, 114, 100, 16, 104, 34, 49], ⟨358, true, (152663/1000000)⟩⟩, ⟨.polynomial 19, [104, 31, 102, 34, 67, 115, 89], ⟨579, true, (212511/1000000)⟩⟩, ⟨.polynomial 23, [116, 28, 32, 112, 33, 111, 97], ⟨789, true, (171243/1000000)⟩⟩, ⟨.polynomial 24, [71, 110, 122, 31, 123, 18, 96], ⟨456, true, (55379/200000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (55379/200000)⟩, ⟨789, true, (171243/1000000)⟩, ⟨579, true, (212511/1000000)⟩, ⟨358, true, (152663/1000000)⟩, ⟨689, true, (248009/1000000)⟩, ⟨168, true, (4292/15625)⟩, ⟨167, true, (13959/100000)⟩, ⟨469, true, (261421/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 28, [49, 111, 27, 13, 68, 55, 93], ⟨256, true, (58139/250000)⟩⟩, ⟨.polynomial 97, [62, 44, 119, 110, 13, 107, 82], ⟨47, true, (69357/500000)⟩⟩, ⟨.polynomial 118, [57, 63, 27, 116, 117, 66, 86], ⟨347, true, (803/8000)⟩⟩, ⟨.polynomial 113, [36, 121, 75, 113, 50, 64, 102], ⟨578, true, (34851/200000)⟩⟩, ⟨.polynomial 114, [36, 122, 44, 114, 50, 65, 103], ⟨178, true, (177619/1000000)⟩⟩, ⟨.polynomial 33, [130, 7, 122, 40, 52, 110, 99], ⟨279, true, (18197/100000)⟩⟩, ⟨.polynomial 99, [57, 4, 120], ⟨24, true, (200553/500000)⟩⟩, ⟨.polynomial 35, [20, 130, 6], ⟨25, true, (54733/125000)⟩⟩]
def state45 : List Endpoint := [⟨25, true, (54733/125000)⟩, ⟨24, true, (200553/500000)⟩, ⟨279, true, (18197/100000)⟩, ⟨178, true, (177619/1000000)⟩, ⟨578, true, (34851/200000)⟩, ⟨347, true, (803/8000)⟩, ⟨47, true, (69357/500000)⟩, ⟨256, true, (58139/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨25, true, (54733/125000)⟩, ⟨24, true, (200553/500000)⟩, ⟨279, true, (18197/100000)⟩, ⟨178, true, (177619/1000000)⟩, ⟨578, true, (34851/200000)⟩, ⟨347, true, (803/8000)⟩, ⟨47, true, (69357/500000)⟩, ⟨256, true, (58139/250000)⟩, ⟨456, true, (55379/200000)⟩, ⟨789, true, (171243/1000000)⟩, ⟨579, true, (212511/1000000)⟩, ⟨358, true, (152663/1000000)⟩, ⟨689, true, (248009/1000000)⟩, ⟨168, true, (4292/15625)⟩, ⟨167, true, (13959/100000)⟩, ⟨469, true, (261421/1000000)⟩, ⟨146, true, (7423/25000)⟩, ⟨136, true, (21533/125000)⟩, ⟨269, true, (118389/1000000)⟩, ⟨148, true, (106373/1000000)⟩, ⟨48, true, (149117/1000000)⟩, ⟨26, true, (28077/250000)⟩, ⟨189, true, (18851/200000)⟩, ⟨139, true, (1928/15625)⟩, ⟨345, true, (148499/1000000)⟩, ⟨37, true, (140631/1000000)⟩, ⟨239, true, (180351/1000000)⟩, ⟨16, true, (104109/1000000)⟩, ⟨36, true, (72559/500000)⟩, ⟨368, true, (84283/250000)⟩, ⟨135, true, (11463/25000)⟩, ⟨268, true, (342163/1000000)⟩, ⟨246, true, (47883/125000)⟩, ⟨245, true, (192919/500000)⟩, ⟨79, true, (35783/100000)⟩, ⟨58, true, (97811/200000)⟩, ⟨57, true, (382787/1000000)⟩, ⟨28, true, (5553/15625)⟩, ⟨35, true, (702681/1000000)⟩, ⟨267, true, (72599/500000)⟩, ⟨27, true, (10587/62500)⟩, ⟨378, true, (4073/31250)⟩, ⟨57, false, (585047/1000000)⟩, ⟨146, false, (266431/500000)⟩, ⟨157, true, (6813/25000)⟩, ⟨479, true, (43533/200000)⟩, ⟨179, true, (21009/200000)⟩, ⟨468, true, (118249/1000000)⟩, ⟨369, true, (39591/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 31, 32, 33, 35, 36, 39, 41, 43, 45, 46, 53, 57, 58, 59, 60, 62, 65, 66, 67, 68, 71, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 100, [21, 27, 82], ⟨12, true, (309417/1000000)⟩⟩, ⟨.polynomial 101, [22, 91, 19], ⟨29, true, (323697/1000000)⟩⟩, ⟨.polynomial 37, [27, 8, 7], ⟨34, true, (9493/25000)⟩⟩, ⟨.polynomial 38, [31, 93, 51], ⟨39, true, (436073/1000000)⟩⟩, ⟨.polynomial 40, [99, 98, 12], ⟨45, true, (92579/200000)⟩⟩, ⟨.polynomial 41, [100, 32, 21], ⟨14, true, (494029/1000000)⟩⟩, ⟨.polynomial 42, [101, 96, 21], ⟨49, true, (447421/1000000)⟩⟩, ⟨.polynomial 102, [34, 99, 21], ⟨17, true, (336699/1000000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (336699/1000000)⟩, ⟨49, true, (447421/1000000)⟩, ⟨14, true, (494029/1000000)⟩, ⟨45, true, (92579/200000)⟩, ⟨39, true, (436073/1000000)⟩, ⟨34, true, (9493/25000)⟩, ⟨29, true, (323697/1000000)⟩, ⟨12, true, (309417/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 46, [99, 98, 20], ⟨89, true, (434009/1000000)⟩⟩, ⟨.polynomial 48, [94, 11, 54], ⟨249, true, (98527/200000)⟩⟩, ⟨.polynomial 49, [93, 91, 14], ⟨258, true, (72051/200000)⟩⟩, ⟨.polynomial 50, [92, 13, 20], ⟨289, true, (446213/1000000)⟩⟩, ⟨.polynomial 51, [17, 88, 57], ⟨349, true, (2569/6250)⟩⟩, ⟨.polynomial 52, [91, 89, 23], ⟨359, true, (398511/1000000)⟩⟩, ⟨.polynomial 55, [6, 82], ⟨127, true, (48513/250000)⟩⟩, ⟨.polynomial 115, [23, 58], ⟨145, true, (26533/200000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (26533/200000)⟩, ⟨127, true, (48513/250000)⟩, ⟨359, true, (398511/1000000)⟩, ⟨349, true, (2569/6250)⟩, ⟨289, true, (446213/1000000)⟩, ⟨258, true, (72051/200000)⟩, ⟨249, true, (98527/200000)⟩, ⟨89, true, (434009/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [15], ⟨15, true, (309417/1000000)⟩⟩, ⟨.polynomial 105, [41], ⟨135, false, (851501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [86, 100, 45, 39, 56, 106, 48], ⟨356, true, (416431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [87, 101, 46, 40, 44, 106, 96], ⟨367, true, (5161/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [88, 102, 47, 41, 16, 46, 43], ⟨369, true, (204169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [89, 103, 48, 42, 14, 11, 95], ⟨469, true, (33131/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [90, 104, 49, 43, 58, 105, 66], ⟨567, true, (201701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [91, 105, 50, 44, 58, 12, 95], ⟨568, true, (154191/500000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (154191/500000)⟩, ⟨567, true, (201701/1000000)⟩, ⟨469, true, (33131/125000)⟩, ⟨369, true, (204169/1000000)⟩, ⟨367, true, (5161/50000)⟩, ⟨356, true, (416431/1000000)⟩, ⟨135, false, (851501/1000000)⟩, ⟨15, true, (309417/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [92, 106, 51, 45, 58, 26, 70], ⟨679, true, (35553/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [93, 107, 52, 46, 16, 13, 47], ⟨689, true, (251703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [93, 107, 115, 66, 21, 59, 101], ⟨457, true, (101289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [94, 108, 116, 67, 122, 59, 74], ⟨467, true, (37141/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [93, 9, 122, 56, 48, 107, 103], ⟨468, true, (119661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 10, 123, 57, 122, 52, 100], ⟨169, true, (3007/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [95, 108, 66, 55, 50, 109, 105], ⟨478, true, (49477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [96, 109, 67, 56, 124, 54, 102], ⟨179, true, (3321/31250)⟩⟩]
def state49 : List Endpoint := [⟨179, true, (3321/31250)⟩, ⟨478, true, (49477/500000)⟩, ⟨169, true, (3007/31250)⟩, ⟨468, true, (119661/1000000)⟩, ⟨467, true, (37141/250000)⟩, ⟨457, true, (101289/500000)⟩, ⟨689, true, (251703/1000000)⟩, ⟨679, true, (35553/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [96, 73, 121, 57, 26, 112, 51], ⟨147, true, (124293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [97, 74, 122, 58, 26, 20, 106], ⟨479, true, (112761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [98, 75, 123, 59, 17, 64, 106], ⟨157, true, (137889/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [98, 43, 129, 130, 36, 35], ⟨26, true, (56539/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [99, 44, 130, 131, 33, 74], ⟨36, true, (4559/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [100, 45, 131, 132, 31, 20], ⟨16, true, (10829/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [101, 46, 132, 133, 100, 22], ⟨146, false, (16629/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [102, 47, 133, 134, 128, 8, 43], ⟨678, true, (52377/500000)⟩⟩]
def state50 : List Endpoint := [⟨678, true, (52377/500000)⟩, ⟨146, false, (16629/31250)⟩, ⟨16, true, (10829/100000)⟩, ⟨36, true, (4559/31250)⟩, ⟨26, true, (56539/500000)⟩, ⟨157, true, (137889/500000)⟩, ⟨479, true, (112761/500000)⟩, ⟨147, true, (124293/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨678, true, (52377/500000)⟩, ⟨146, false, (16629/31250)⟩, ⟨16, true, (10829/100000)⟩, ⟨36, true, (4559/31250)⟩, ⟨26, true, (56539/500000)⟩, ⟨157, true, (137889/500000)⟩, ⟨479, true, (112761/500000)⟩, ⟨147, true, (124293/500000)⟩, ⟨179, true, (3321/31250)⟩, ⟨478, true, (49477/500000)⟩, ⟨169, true, (3007/31250)⟩, ⟨468, true, (119661/1000000)⟩, ⟨467, true, (37141/250000)⟩, ⟨457, true, (101289/500000)⟩, ⟨689, true, (251703/1000000)⟩, ⟨679, true, (35553/200000)⟩, ⟨568, true, (154191/500000)⟩, ⟨567, true, (201701/1000000)⟩, ⟨469, true, (33131/125000)⟩, ⟨369, true, (204169/1000000)⟩, ⟨367, true, (5161/50000)⟩, ⟨135, false, (851501/1000000)⟩, ⟨15, true, (309417/1000000)⟩, ⟨145, true, (26533/200000)⟩, ⟨127, true, (48513/250000)⟩, ⟨359, true, (398511/1000000)⟩, ⟨289, true, (446213/1000000)⟩, ⟨45, true, (92579/200000)⟩, ⟨39, true, (436073/1000000)⟩, ⟨29, true, (323697/1000000)⟩, ⟨279, true, (18197/100000)⟩, ⟨178, true, (177619/1000000)⟩, ⟨347, true, (803/8000)⟩, ⟨47, true, (69357/500000)⟩, ⟨256, true, (58139/250000)⟩, ⟨789, true, (171243/1000000)⟩, ⟨579, true, (212511/1000000)⟩, ⟨358, true, (152663/1000000)⟩, ⟨168, true, (4292/15625)⟩, ⟨146, true, (7423/25000)⟩, ⟨136, true, (21533/125000)⟩, ⟨269, true, (118389/1000000)⟩, ⟨368, true, (84283/250000)⟩, ⟨268, true, (342163/1000000)⟩, ⟨28, true, (5553/15625)⟩, ⟨35, true, (702681/1000000)⟩, ⟨267, true, (72599/500000)⟩, ⟨57, false, (585047/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 35, 36, 38, 42, 43, 45, 46, 47, 49, 50, 51, 53, 56, 57, 58, 69, 71, 77, 78, 79, 82, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [47, 17, 90, 92, 94, 86, 85], ⟨236, true, (61283/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [58, 8, 25, 84, 69, 63, 23], ⟨57, false, (291979/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [50, 14, 48, 85, 71, 95], ⟨47, false, (400209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [51, 15, 49, 86, 87, 81, 45], ⟨378, true, (13103/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,3, false⟩, [57, 40, 79, 81, 49, 32], ⟨37, true, (28129/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [56, 40, 80, 1, 99, 49, 34], ⟨27, true, (86087/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [57, 41, 81, 2, 5, 49, 47], ⟨267, true, (74793/500000)⟩⟩, ⟨.polynomial 60, [97, 27], ⟨35, true, (70307/100000)⟩⟩]
def state51 : List Endpoint := [⟨35, true, (70307/100000)⟩, ⟨267, true, (74793/500000)⟩, ⟨27, true, (86087/500000)⟩, ⟨37, true, (28129/200000)⟩, ⟨378, true, (13103/100000)⟩, ⟨47, false, (400209/1000000)⟩, ⟨57, false, (291979/500000)⟩, ⟨236, true, (61283/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [2, 41, 91], ⟨24, true, (25243/62500)⟩⟩, ⟨.polynomial 106, [13, 101, 43], ⟨25, true, (219317/500000)⟩⟩, ⟨.polynomial 0, [14, 12, 90], ⟨12, true, (4912/15625)⟩⟩, ⟨.polynomial 62, [5, 98, 90], ⟨28, true, (179087/500000)⟩⟩, ⟨.polynomial 63, [7, 45, 44], ⟨34, true, (189867/500000)⟩⟩, ⟨.polynomial 64, [16, 15, 53], ⟨13, true, (213221/500000)⟩⟩, ⟨.polynomial 65, [9, 101, 10], ⟨38, true, (14587/40000)⟩⟩, ⟨.polynomial 66, [18, 103, 34], ⟨39, true, (443057/1000000)⟩⟩]
def state52 : List Endpoint := [⟨39, true, (443057/1000000)⟩, ⟨38, true, (14587/40000)⟩, ⟨13, true, (213221/500000)⟩, ⟨34, true, (189867/500000)⟩, ⟨28, true, (179087/500000)⟩, ⟨12, true, (4912/15625)⟩, ⟨25, true, (219317/500000)⟩, ⟨24, true, (25243/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 107, [109, 18, 55], ⟨14, true, (49821/100000)⟩⟩, ⟨.polynomial 67, [110, 105, 35], ⟨49, true, (56381/125000)⟩⟩, ⟨.polynomial 68, [110, 108, 35], ⟨57, true, (387701/1000000)⟩⟩, ⟨.polynomial 69, [111, 108, 35], ⟨58, true, (247191/500000)⟩⟩, ⟨.polynomial 116, [22, 109, 58], ⟨18, true, (237989/500000)⟩⟩, ⟨.polynomial 70, [111, 109, 36], ⟨79, true, (72753/200000)⟩⟩, ⟨.polynomial 71, [111, 110, 36], ⟨89, true, (437703/1000000)⟩⟩, ⟨.polynomial 72, [106, 104, 36], ⟨245, true, (194289/500000)⟩⟩]
def state53 : List Endpoint := [⟨245, true, (194289/500000)⟩, ⟨89, true, (437703/1000000)⟩, ⟨79, true, (72753/200000)⟩, ⟨18, true, (237989/500000)⟩, ⟨58, true, (247191/500000)⟩, ⟨57, true, (387701/1000000)⟩, ⟨49, true, (56381/125000)⟩, ⟨14, true, (49821/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 108, [107, 48, 31], ⟨124, true, (267819/500000)⟩⟩, ⟨.polynomial 73, [108, 18, 37], ⟨246, true, (7823/20000)⟩⟩, ⟨.polynomial 74, [109, 56, 32], ⟨249, true, (125123/250000)⟩⟩, ⟨.polynomial 75, [51, 106, 58], ⟨128, true, (464671/1000000)⟩⟩, ⟨.polynomial 76, [21, 107, 28], ⟨268, true, (17367/50000)⟩⟩, ⟨.polynomial 119, [61, 105, 36], ⟨134, true, (441961/1000000)⟩⟩, ⟨.polynomial 78, [107, 106, 35], ⟨135, true, (230889/500000)⟩⟩, ⟨.polynomial 80, [107, 27, 62], ⟨138, true, (401649/1000000)⟩⟩]
def state54 : List Endpoint := [⟨138, true, (401649/1000000)⟩, ⟨135, true, (230889/500000)⟩, ⟨134, true, (441961/1000000)⟩, ⟨268, true, (17367/50000)⟩, ⟨128, true, (464671/1000000)⟩, ⟨249, true, (125123/250000)⟩, ⟨246, true, (7823/20000)⟩, ⟨124, true, (267819/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 81, [52, 28, 32], ⟨368, true, (84751/250000)⟩⟩, ⟨.polynomial 4, [20, 125, 25, 126, 95], ⟨36, true, (145943/1000000)⟩⟩, ⟨.polynomial 109, [17, 126, 127, 56, 96], ⟨16, true, (54427/500000)⟩⟩, ⟨.polynomial 83, [129, 4, 21, 121, 99], ⟨123, true, (184739/1000000)⟩⟩, ⟨.polynomial 84, [130, 61, 20, 122, 100], ⟨239, true, (91657/500000)⟩⟩, ⟨.polynomial 8, [29, 112, 21, 114, 90], ⟨37, true, (28311/200000)⟩⟩, ⟨.polynomial 110, [28, 7, 60, 124, 102], ⟨125, true, (20599/62500)⟩⟩, ⟨.polynomial 86, [31, 113, 66, 76, 97], ⟨345, true, (155223/1000000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (155223/1000000)⟩, ⟨125, true, (20599/62500)⟩, ⟨37, true, (28311/200000)⟩, ⟨239, true, (91657/500000)⟩, ⟨123, true, (184739/1000000)⟩, ⟨16, true, (54427/500000)⟩, ⟨36, true, (145943/1000000)⟩, ⟨368, true, (84751/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨345, true, (155223/1000000)⟩, ⟨125, true, (20599/62500)⟩, ⟨37, true, (28311/200000)⟩, ⟨239, true, (91657/500000)⟩, ⟨123, true, (184739/1000000)⟩, ⟨16, true, (54427/500000)⟩, ⟨36, true, (145943/1000000)⟩, ⟨368, true, (84751/250000)⟩, ⟨138, true, (401649/1000000)⟩, ⟨135, true, (230889/500000)⟩, ⟨134, true, (441961/1000000)⟩, ⟨268, true, (17367/50000)⟩, ⟨128, true, (464671/1000000)⟩, ⟨249, true, (125123/250000)⟩, ⟨246, true, (7823/20000)⟩, ⟨124, true, (267819/500000)⟩, ⟨245, true, (194289/500000)⟩, ⟨89, true, (437703/1000000)⟩, ⟨79, true, (72753/200000)⟩, ⟨18, true, (237989/500000)⟩, ⟨58, true, (247191/500000)⟩, ⟨57, true, (387701/1000000)⟩, ⟨49, true, (56381/125000)⟩, ⟨14, true, (49821/100000)⟩, ⟨38, true, (14587/40000)⟩, ⟨13, true, (213221/500000)⟩, ⟨28, true, (179087/500000)⟩, ⟨12, true, (4912/15625)⟩, ⟨25, true, (219317/500000)⟩, ⟨24, true, (25243/62500)⟩, ⟨35, true, (70307/100000)⟩, ⟨267, true, (74793/500000)⟩, ⟨27, true, (86087/500000)⟩, ⟨378, true, (13103/100000)⟩, ⟨47, false, (400209/1000000)⟩, ⟨57, false, (291979/500000)⟩, ⟨236, true, (61283/500000)⟩, ⟨146, false, (16629/31250)⟩, ⟨157, true, (137889/500000)⟩, ⟨479, true, (112761/500000)⟩, ⟨147, true, (124293/500000)⟩, ⟨179, true, (3321/31250)⟩, ⟨478, true, (49477/500000)⟩, ⟨169, true, (3007/31250)⟩, ⟨468, true, (119661/1000000)⟩, ⟨467, true, (37141/250000)⟩, ⟨369, true, (204169/1000000)⟩, ⟨135, false, (851501/1000000)⟩, ⟨15, true, (309417/1000000)⟩, ⟨145, true, (26533/200000)⟩, ⟨127, true, (48513/250000)⟩, ⟨359, true, (398511/1000000)⟩, ⟨289, true, (446213/1000000)⟩, ⟨45, true, (92579/200000)⟩, ⟨256, true, (58139/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨268, false, (1778931/3137500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 45, 46, 47, 48, 49, 50, 51, 52, 59, 61, 62, 63, 64, 65, 66, 67, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 9, [30, 77, 48, 51, 47], ⟨59, true, (110799/500000)⟩⟩, ⟨.polynomial 10, [26, 78, 99, 10, 67], ⟨139, true, (3129/25000)⟩⟩, ⟨.polynomial 117, [21, 79, 100, 80, 68], ⟨189, true, (24321/250000)⟩⟩, ⟨.polynomial 87, [18, 46, 90, 83, 40], ⟨129, true, (14139/125000)⟩⟩, ⟨.polynomial 111, [104, 58, 103, 18, 61], ⟨26, true, (7193/62500)⟩⟩, ⟨.polynomial 12, [29, 86, 25, 90, 66], ⟨48, true, (150481/1000000)⟩⟩, ⟨.polynomial 88, [91, 84, 14, 87, 67], ⟨148, true, (107917/1000000)⟩⟩, ⟨.polynomial 89, [94, 29, 50, 36, 3, 107, 75], ⟨269, true, (12129/100000)⟩⟩]
def state56 : List Endpoint := [⟨269, true, (12129/100000)⟩, ⟨148, true, (107917/1000000)⟩, ⟨48, true, (150481/1000000)⟩, ⟨26, true, (7193/62500)⟩, ⟨129, true, (14139/125000)⟩, ⟨189, true, (24321/250000)⟩, ⟨139, true, (3129/25000)⟩, ⟨59, true, (110799/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 13, [12, 107, 95, 38, 44, 56, 83], ⟨136, true, (174623/1000000)⟩⟩, ⟨.polynomial 90, [24, 108, 96, 62, 23, 57, 84], ⟨146, true, (77497/250000)⟩⟩, ⟨.polynomial 91, [24, 9, 2, 63, 23, 109, 85], ⟨469, true, (137223/500000)⟩⟩, ⟨.polynomial 92, [98, 32, 42, 59, 61, 110, 86], ⟨167, true, (145489/1000000)⟩⟩, ⟨.polynomial 93, [99, 32, 23, 60, 24, 111, 87], ⟨168, true, (285021/1000000)⟩⟩, ⟨.polynomial 94, [24, 12, 65, 112, 5, 33, 88], ⟨689, true, (64649/250000)⟩⟩, ⟨.polynomial 112, [14, 108, 95, 16, 99, 35, 48], ⟨358, true, (79529/500000)⟩⟩, ⟨.polynomial 19, [99, 32, 97, 35, 66, 109, 85], ⟨579, true, (216427/1000000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (216427/1000000)⟩, ⟨358, true, (79529/500000)⟩, ⟨689, true, (64649/250000)⟩, ⟨168, true, (285021/1000000)⟩, ⟨167, true, (145489/1000000)⟩, ⟨469, true, (137223/500000)⟩, ⟨146, true, (77497/250000)⟩, ⟨136, true, (174623/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 23, [110, 29, 33, 106, 34, 105, 92], ⟨789, true, (175481/1000000)⟩⟩, ⟨.polynomial 24, [70, 104, 116, 32, 117, 18, 91], ⟨456, true, (142493/500000)⟩⟩, ⟨.polynomial 120, [71, 105, 67, 13, 66, 32, 86], ⟨256, true, (119089/500000)⟩⟩, ⟨.polynomial 97, [61, 44, 113, 29, 13, 102, 78], ⟨47, true, (141007/1000000)⟩⟩, ⟨.polynomial 118, [56, 62, 27, 110, 111, 65, 82], ⟨347, true, (101363/1000000)⟩⟩, ⟨.polynomial 113, [37, 115, 74, 107, 49, 63, 97], ⟨578, true, (44417/250000)⟩⟩, ⟨.polynomial 114, [37, 116, 45, 108, 49, 64, 98], ⟨178, true, (46107/250000)⟩⟩, ⟨.polynomial 33, [124, 7, 116, 41, 51, 105, 94], ⟨279, true, (11581/62500)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (11581/62500)⟩, ⟨178, true, (46107/250000)⟩, ⟨578, true, (44417/250000)⟩, ⟨347, true, (101363/1000000)⟩, ⟨47, true, (141007/1000000)⟩, ⟨256, true, (119089/500000)⟩, ⟨456, true, (142493/500000)⟩, ⟨789, true, (175481/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 35, [19, 123, 5], ⟨25, true, (223133/500000)⟩⟩, ⟨.polynomial 100, [20, 30, 112], ⟨12, true, (158471/500000)⟩⟩, ⟨.polynomial 101, [21, 121, 18], ⟨29, true, (164689/500000)⟩⟩, ⟨.polynomial 37, [29, 7, 6], ⟨34, true, (15357/40000)⟩⟩, ⟨.polynomial 38, [34, 123, 74], ⟨39, true, (55389/125000)⟩⟩, ⟨.polynomial 40, [129, 128, 11], ⟨45, true, (235493/500000)⟩⟩, ⟨.polynomial 121, [0, 97, 86], ⟨59, false, (9646/15625)⟩⟩, ⟨.polynomial 41, [131, 36, 21], ⟨14, true, (255921/500000)⟩⟩]
def state59 : List Endpoint := [⟨14, true, (255921/500000)⟩, ⟨59, false, (9646/15625)⟩, ⟨45, true, (235493/500000)⟩, ⟨39, true, (55389/125000)⟩, ⟨34, true, (15357/40000)⟩, ⟨29, true, (164689/500000)⟩, ⟨12, true, (158471/500000)⟩, ⟨25, true, (223133/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨14, true, (255921/500000)⟩, ⟨59, false, (9646/15625)⟩, ⟨45, true, (235493/500000)⟩, ⟨39, true, (55389/125000)⟩, ⟨34, true, (15357/40000)⟩, ⟨29, true, (164689/500000)⟩, ⟨12, true, (158471/500000)⟩, ⟨25, true, (223133/500000)⟩, ⟨279, true, (11581/62500)⟩, ⟨178, true, (46107/250000)⟩, ⟨578, true, (44417/250000)⟩, ⟨347, true, (101363/1000000)⟩, ⟨47, true, (141007/1000000)⟩, ⟨256, true, (119089/500000)⟩, ⟨456, true, (142493/500000)⟩, ⟨789, true, (175481/1000000)⟩, ⟨579, true, (216427/1000000)⟩, ⟨358, true, (79529/500000)⟩, ⟨689, true, (64649/250000)⟩, ⟨168, true, (285021/1000000)⟩, ⟨167, true, (145489/1000000)⟩, ⟨469, true, (137223/500000)⟩, ⟨146, true, (77497/250000)⟩, ⟨136, true, (174623/1000000)⟩, ⟨269, true, (12129/100000)⟩, ⟨148, true, (107917/1000000)⟩, ⟨48, true, (150481/1000000)⟩, ⟨26, true, (7193/62500)⟩, ⟨189, true, (24321/250000)⟩, ⟨139, true, (3129/25000)⟩, ⟨59, true, (110799/500000)⟩, ⟨345, true, (155223/1000000)⟩, ⟨37, true, (28311/200000)⟩, ⟨239, true, (91657/500000)⟩, ⟨16, true, (54427/500000)⟩, ⟨36, true, (145943/1000000)⟩, ⟨368, true, (84751/250000)⟩, ⟨135, true, (230889/500000)⟩, ⟨268, true, (17367/50000)⟩, ⟨246, true, (7823/20000)⟩, ⟨245, true, (194289/500000)⟩, ⟨79, true, (72753/200000)⟩, ⟨58, true, (247191/500000)⟩, ⟨57, true, (387701/1000000)⟩, ⟨28, true, (179087/500000)⟩, ⟨35, true, (70307/100000)⟩, ⟨267, true, (74793/500000)⟩, ⟨27, true, (86087/500000)⟩, ⟨378, true, (13103/100000)⟩, ⟨57, false, (291979/500000)⟩, ⟨146, false, (16629/31250)⟩, ⟨157, true, (137889/500000)⟩, ⟨479, true, (112761/500000)⟩, ⟨147, true, (124293/500000)⟩, ⟨179, true, (3321/31250)⟩, ⟨468, true, (119661/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 37, 38, 39, 41, 43, 46, 48, 50, 52, 53, 58, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 76, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 42, [100, 95, 21], ⟨49, true, (230223/500000)⟩⟩, ⟨.polynomial 102, [35, 98, 21], ⟨17, true, (347343/1000000)⟩⟩, ⟨.polynomial 46, [98, 97, 20], ⟨89, true, (111149/250000)⟩⟩, ⟨.polynomial 48, [93, 11, 55], ⟨249, true, (251909/500000)⟩⟩, ⟨.polynomial 49, [92, 90, 14], ⟨258, true, (90917/250000)⟩⟩, ⟨.polynomial 50, [91, 13, 20], ⟨289, true, (453777/1000000)⟩⟩, ⟨.polynomial 122, [17, 89, 59], ⟨134, true, (442949/1000000)⟩⟩, ⟨.polynomial 51, [18, 89, 59], ⟨349, true, (83977/200000)⟩⟩]
def state60 : List Endpoint := [⟨349, true, (83977/200000)⟩, ⟨134, true, (442949/1000000)⟩, ⟨289, true, (453777/1000000)⟩, ⟨258, true, (90917/250000)⟩, ⟨249, true, (251909/500000)⟩, ⟨89, true, (111149/250000)⟩, ⟨17, true, (347343/1000000)⟩, ⟨49, true, (230223/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 52, [92, 90, 24], ⟨359, true, (402427/1000000)⟩⟩, ⟨.polynomial 55, [7, 83], ⟨127, true, (100093/500000)⟩⟩, ⟨.polynomial 115, [24, 60], ⟨145, true, (68373/500000)⟩⟩, ⟨.polynomial 57, [17], ⟨15, true, (158471/500000)⟩⟩, ⟨.polynomial 105, [43], ⟨135, false, (844777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [87, 100, 47, 40, 58, 106, 50], ⟨356, true, (104633/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [88, 101, 48, 41, 46, 106, 97], ⟨367, true, (51709/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [89, 102, 49, 42, 18, 48, 44], ⟨369, true, (207991/1000000)⟩⟩]
def state61 : List Endpoint := [⟨369, true, (207991/1000000)⟩, ⟨367, true, (51709/500000)⟩, ⟨356, true, (104633/250000)⟩, ⟨135, false, (844777/1000000)⟩, ⟨15, true, (158471/500000)⟩, ⟨145, true, (68373/500000)⟩, ⟨127, true, (100093/500000)⟩, ⟨359, true, (402427/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [90, 103, 50, 43, 15, 12, 96], ⟨469, true, (275027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [91, 104, 51, 44, 60, 105, 68], ⟨567, true, (51193/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [92, 105, 52, 45, 60, 13, 96], ⟨568, true, (155989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [93, 106, 53, 46, 60, 27, 73], ⟨679, true, (45343/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [94, 107, 54, 47, 17, 14, 48], ⟨689, true, (130673/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [94, 107, 115, 68, 23, 61, 102], ⟨457, true, (204369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [95, 108, 116, 69, 122, 61, 77], ⟨467, true, (75229/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [94, 9, 122, 58, 49, 108, 104], ⟨468, true, (120447/1000000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (120447/1000000)⟩, ⟨467, true, (75229/500000)⟩, ⟨457, true, (204369/1000000)⟩, ⟨689, true, (130673/500000)⟩, ⟨679, true, (45343/250000)⟩, ⟨568, true, (155989/500000)⟩, ⟨567, true, (51193/250000)⟩, ⟨469, true, (275027/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 10, 123, 59, 122, 53, 101], ⟨169, true, (24103/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [96, 109, 68, 57, 51, 110, 106], ⟨478, true, (49549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 110, 69, 58, 124, 55, 103], ⟨179, true, (4289/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [97, 75, 121, 59, 27, 20, 52], ⟨147, true, (254977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [98, 76, 122, 60, 27, 20, 107], ⟨479, true, (1843/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [99, 77, 123, 61, 17, 66, 107], ⟨157, true, (69537/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [99, 44, 129, 130, 34, 75], ⟨36, true, (36627/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [100, 45, 130, 131, 31, 19], ⟨16, true, (22341/200000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (22341/200000)⟩, ⟨36, true, (36627/250000)⟩, ⟨157, true, (69537/250000)⟩, ⟨479, true, (1843/8000)⟩, ⟨147, true, (254977/1000000)⟩, ⟨179, true, (4289/40000)⟩, ⟨478, true, (49549/500000)⟩, ⟨169, true, (24103/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨16, true, (22341/200000)⟩, ⟨36, true, (36627/250000)⟩, ⟨157, true, (69537/250000)⟩, ⟨479, true, (1843/8000)⟩, ⟨147, true, (254977/1000000)⟩, ⟨179, true, (4289/40000)⟩, ⟨478, true, (49549/500000)⟩, ⟨169, true, (24103/250000)⟩, ⟨468, true, (120447/1000000)⟩, ⟨467, true, (75229/500000)⟩, ⟨457, true, (204369/1000000)⟩, ⟨689, true, (130673/500000)⟩, ⟨679, true, (45343/250000)⟩, ⟨568, true, (155989/500000)⟩, ⟨567, true, (51193/250000)⟩, ⟨469, true, (275027/1000000)⟩, ⟨369, true, (207991/1000000)⟩, ⟨367, true, (51709/500000)⟩, ⟨135, false, (844777/1000000)⟩, ⟨15, true, (158471/500000)⟩, ⟨145, true, (68373/500000)⟩, ⟨127, true, (100093/500000)⟩, ⟨359, true, (402427/1000000)⟩, ⟨289, true, (453777/1000000)⟩, ⟨59, false, (9646/15625)⟩, ⟨45, true, (235493/500000)⟩, ⟨39, true, (55389/125000)⟩, ⟨29, true, (164689/500000)⟩, ⟨25, true, (223133/500000)⟩, ⟨279, true, (11581/62500)⟩, ⟨178, true, (46107/250000)⟩, ⟨578, true, (44417/250000)⟩, ⟨347, true, (101363/1000000)⟩, ⟨47, true, (141007/1000000)⟩, ⟨256, true, (119089/500000)⟩, ⟨456, true, (142493/500000)⟩, ⟨789, true, (175481/1000000)⟩, ⟨579, true, (216427/1000000)⟩, ⟨358, true, (79529/500000)⟩, ⟨168, true, (285021/1000000)⟩, ⟨146, true, (77497/250000)⟩, ⟨136, true, (174623/1000000)⟩, ⟨269, true, (12129/100000)⟩, ⟨26, true, (7193/62500)⟩, ⟨59, true, (110799/500000)⟩, ⟨368, true, (84751/250000)⟩, ⟨268, true, (17367/50000)⟩, ⟨79, true, (72753/200000)⟩, ⟨28, true, (179087/500000)⟩, ⟨35, true, (70307/100000)⟩, ⟨267, true, (74793/500000)⟩, ⟨57, false, (291979/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 54, 55, 56, 59, 62, 68, 70, 73, 76, 77, 78, 81, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [65, 35, 94, 95, 64, 20], ⟨146, false, (265789/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [66, 36, 95, 96, 91, 7, 32], ⟨678, true, (105233/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,9, true⟩, [53, 16, 94, 96, 46, 49], ⟨69, true, (93223/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [54, 17, 95, 97, 99, 92, 91], ⟨236, true, (122621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [64, 8, 25, 90, 75, 69, 23], ⟨57, false, (583159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [57, 14, 55, 91, 77, 100], ⟨47, false, (395137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [58, 15, 56, 92, 93, 87, 51], ⟨378, true, (65661/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,3, false⟩, [64, 44, 85, 87, 56, 33], ⟨37, true, (70781/500000)⟩⟩]
def state64 : List Endpoint := [⟨37, true, (70781/500000)⟩, ⟨378, true, (65661/500000)⟩, ⟨47, false, (395137/1000000)⟩, ⟨57, false, (583159/1000000)⟩, ⟨236, true, (122621/1000000)⟩, ⟨69, true, (93223/1000000)⟩, ⟨678, true, (105233/1000000)⟩, ⟨146, false, (265789/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [63, 44, 86, 1, 104, 56, 35], ⟨27, true, (5429/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [64, 45, 87, 2, 5, 55, 51], ⟨267, true, (4753/31250)⟩⟩, ⟨.polynomial 60, [102, 27], ⟨35, true, (175817/250000)⟩⟩, ⟨.polynomial 61, [2, 44, 97], ⟨24, true, (81547/200000)⟩⟩, ⟨.polynomial 0, [55, 12, 95], ⟨12, true, (319793/1000000)⟩⟩, ⟨.polynomial 62, [4, 103, 95], ⟨28, true, (22483/62500)⟩⟩, ⟨.polynomial 63, [6, 47, 46], ⟨34, true, (95983/250000)⟩⟩, ⟨.polynomial 64, [16, 15, 56], ⟨13, true, (108209/250000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (108209/250000)⟩, ⟨34, true, (95983/250000)⟩, ⟨28, true, (22483/62500)⟩, ⟨12, true, (319793/1000000)⟩, ⟨24, true, (81547/200000)⟩, ⟨35, true, (175817/250000)⟩, ⟨267, true, (4753/31250)⟩, ⟨27, true, (5429/31250)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [8, 106, 9], ⟨38, true, (91471/250000)⟩⟩, ⟨.polynomial 66, [18, 14, 33], ⟨39, true, (223861/500000)⟩⟩, ⟨.polynomial 107, [113, 18, 58], ⟨14, true, (514693/1000000)⟩⟩, ⟨.polynomial 67, [114, 16, 34], ⟨49, true, (369/800)⟩⟩, ⟨.polynomial 68, [114, 112, 34], ⟨57, true, (97693/250000)⟩⟩, ⟨.polynomial 69, [115, 112, 34], ⟨58, true, (248989/500000)⟩⟩, ⟨.polynomial 116, [22, 113, 61], ⟨18, true, (244863/500000)⟩⟩, ⟨.polynomial 70, [115, 20, 35], ⟨79, true, (73519/200000)⟩⟩]
def state66 : List Endpoint := [⟨79, true, (73519/200000)⟩, ⟨18, true, (244863/500000)⟩, ⟨58, true, (248989/500000)⟩, ⟨57, true, (97693/250000)⟩, ⟨49, true, (369/800)⟩, ⟨14, true, (514693/1000000)⟩, ⟨39, true, (223861/500000)⟩, ⟨38, true, (91471/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 71, [115, 21, 35], ⟨89, true, (447569/1000000)⟩⟩, ⟨.polynomial 72, [111, 109, 35], ⟨245, true, (390369/1000000)⟩⟩, ⟨.polynomial 108, [112, 47, 30], ⟨124, true, (548163/1000000)⟩⟩, ⟨.polynomial 73, [113, 17, 36], ⟨246, true, (197777/500000)⟩⟩, ⟨.polynomial 74, [114, 57, 31], ⟨249, true, (508671/1000000)⟩⟩, ⟨.polynomial 75, [50, 111, 59], ⟨128, true, (238807/500000)⟩⟩, ⟨.polynomial 76, [20, 112, 28], ⟨268, true, (350329/1000000)⟩⟩, ⟨.polynomial 119, [63, 110, 35], ⟨134, true, (22467/50000)⟩⟩]
def state67 : List Endpoint := [⟨134, true, (22467/50000)⟩, ⟨268, true, (350329/1000000)⟩, ⟨128, true, (238807/500000)⟩, ⟨249, true, (508671/1000000)⟩, ⟨246, true, (197777/500000)⟩, ⟨124, true, (548163/1000000)⟩, ⟨245, true, (390369/1000000)⟩, ⟨89, true, (447569/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 78, [112, 111, 34], ⟨135, true, (116037/250000)⟩⟩, ⟨.polynomial 80, [112, 26, 63], ⟨138, true, (327/800)⟩⟩, ⟨.polynomial 81, [51, 27, 32], ⟨368, true, (339973/1000000)⟩⟩, ⟨.polynomial 4, [20, 129, 24, 130, 100], ⟨36, true, (29307/200000)⟩⟩, ⟨.polynomial 109, [17, 130, 131, 55, 101], ⟨16, true, (112089/1000000)⟩⟩, ⟨.polynomial 123, [131, 13, 81, 129, 32], ⟨69, true, (46981/500000)⟩⟩, ⟨.polynomial 83, [134, 5, 22, 127, 105], ⟨123, true, (7481/40000)⟩⟩, ⟨.polynomial 84, [135, 61, 21, 128, 106], ⟨239, true, (37043/200000)⟩⟩]
def state68 : List Endpoint := [⟨239, true, (37043/200000)⟩, ⟨123, true, (7481/40000)⟩, ⟨69, true, (46981/500000)⟩, ⟨16, true, (112089/1000000)⟩, ⟨36, true, (29307/200000)⟩, ⟨368, true, (339973/1000000)⟩, ⟨138, true, (327/800)⟩, ⟨135, true, (116037/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨239, true, (37043/200000)⟩, ⟨123, true, (7481/40000)⟩, ⟨69, true, (46981/500000)⟩, ⟨16, true, (112089/1000000)⟩, ⟨36, true, (29307/200000)⟩, ⟨368, true, (339973/1000000)⟩, ⟨138, true, (327/800)⟩, ⟨135, true, (116037/250000)⟩, ⟨134, true, (22467/50000)⟩, ⟨268, true, (350329/1000000)⟩, ⟨128, true, (238807/500000)⟩, ⟨249, true, (508671/1000000)⟩, ⟨246, true, (197777/500000)⟩, ⟨124, true, (548163/1000000)⟩, ⟨245, true, (390369/1000000)⟩, ⟨89, true, (447569/1000000)⟩, ⟨79, true, (73519/200000)⟩, ⟨18, true, (244863/500000)⟩, ⟨58, true, (248989/500000)⟩, ⟨57, true, (97693/250000)⟩, ⟨49, true, (369/800)⟩, ⟨14, true, (514693/1000000)⟩, ⟨39, true, (223861/500000)⟩, ⟨38, true, (91471/250000)⟩, ⟨13, true, (108209/250000)⟩, ⟨28, true, (22483/62500)⟩, ⟨12, true, (319793/1000000)⟩, ⟨24, true, (81547/200000)⟩, ⟨35, true, (175817/250000)⟩, ⟨267, true, (4753/31250)⟩, ⟨27, true, (5429/31250)⟩, ⟨378, true, (65661/500000)⟩, ⟨47, false, (395137/1000000)⟩, ⟨57, false, (583159/1000000)⟩, ⟨236, true, (122621/1000000)⟩, ⟨146, false, (265789/500000)⟩, ⟨157, true, (69537/250000)⟩, ⟨479, true, (1843/8000)⟩, ⟨147, true, (254977/1000000)⟩, ⟨179, true, (4289/40000)⟩, ⟨478, true, (49549/500000)⟩, ⟨169, true, (24103/250000)⟩, ⟨468, true, (120447/1000000)⟩, ⟨679, true, (45343/250000)⟩, ⟨369, true, (207991/1000000)⟩, ⟨135, false, (844777/1000000)⟩, ⟨15, true, (158471/500000)⟩, ⟨145, true, (68373/500000)⟩, ⟨127, true, (100093/500000)⟩, ⟨359, true, (402427/1000000)⟩, ⟨289, true, (453777/1000000)⟩, ⟨59, false, (9646/15625)⟩, ⟨45, true, (235493/500000)⟩, ⟨25, true, (223133/500000)⟩, ⟨256, true, (119089/500000)⟩, ⟨358, true, (79529/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 39, 42, 43, 44, 45, 46, 47, 48, 52, 56, 58, 59, 60, 61, 62, 63, 64, 65, 68, 74, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 8, [28, 82, 22, 84, 61], ⟨37, true, (35539/250000)⟩⟩, ⟨.polynomial 110, [54, 8, 47, 94, 72], ⟨125, true, (337207/1000000)⟩⟩, ⟨.polynomial 86, [30, 83, 54, 57, 67], ⟨345, true, (16009/100000)⟩⟩, ⟨.polynomial 9, [31, 80, 49, 52, 48], ⟨59, true, (228403/1000000)⟩⟩, ⟨.polynomial 117, [21, 81, 101, 82, 70], ⟨189, true, (49611/500000)⟩⟩, ⟨.polynomial 87, [18, 46, 92, 85, 40], ⟨129, true, (11569/100000)⟩⟩, ⟨.polynomial 111, [105, 60, 104, 18, 64], ⟨26, true, (58469/500000)⟩⟩, ⟨.polynomial 12, [30, 88, 25, 92, 69], ⟨48, true, (151323/1000000)⟩⟩]
def state69 : List Endpoint := [⟨48, true, (151323/1000000)⟩, ⟨26, true, (58469/500000)⟩, ⟨129, true, (11569/100000)⟩, ⟨189, true, (49611/500000)⟩, ⟨59, true, (228403/1000000)⟩, ⟨345, true, (16009/100000)⟩, ⟨125, true, (337207/1000000)⟩, ⟨37, true, (35539/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 88, [93, 86, 14, 89, 70], ⟨148, true, (109161/1000000)⟩⟩, ⟨.polynomial 124, [31, 86, 106, 58, 60], ⟨139, true, (12807/100000)⟩⟩, ⟨.polynomial 89, [97, 30, 51, 37, 4, 109, 78], ⟨269, true, (61731/500000)⟩⟩, ⟨.polynomial 13, [12, 109, 98, 39, 45, 57, 86], ⟨136, true, (551/3125)⟩⟩, ⟨.polynomial 90, [25, 110, 99, 64, 24, 58, 87], ⟨146, true, (63811/200000)⟩⟩, ⟨.polynomial 91, [25, 9, 2, 65, 24, 111, 88], ⟨469, true, (283769/1000000)⟩⟩, ⟨.polynomial 92, [101, 33, 43, 60, 62, 112, 89], ⟨167, true, (74757/500000)⟩⟩, ⟨.polynomial 93, [102, 33, 24, 61, 25, 113, 90], ⟨168, true, (292411/1000000)⟩⟩]
def state70 : List Endpoint := [⟨168, true, (292411/1000000)⟩, ⟨167, true, (74757/500000)⟩, ⟨469, true, (283769/1000000)⟩, ⟨146, true, (63811/200000)⟩, ⟨136, true, (551/3125)⟩, ⟨269, true, (61731/500000)⟩, ⟨139, true, (12807/100000)⟩, ⟨148, true, (109161/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 94, [25, 12, 66, 114, 5, 34, 91], ⟨689, true, (26623/100000)⟩⟩, ⟨.polynomial 112, [14, 111, 98, 16, 102, 36, 49], ⟨358, true, (163109/1000000)⟩⟩, ⟨.polynomial 19, [102, 33, 100, 36, 67, 112, 88], ⟨579, true, (219253/1000000)⟩⟩, ⟨.polynomial 23, [113, 30, 34, 109, 35, 108, 95], ⟨789, true, (178429/1000000)⟩⟩, ⟨.polynomial 24, [72, 107, 118, 33, 119, 18, 94], ⟨456, true, (58209/200000)⟩⟩, ⟨.polynomial 120, [73, 108, 68, 14, 67, 33, 89], ⟨256, true, (2459/10000)⟩⟩, ⟨.polynomial 97, [62, 46, 116, 30, 14, 105, 82], ⟨47, true, (71561/500000)⟩⟩, ⟨.polynomial 125, [49, 54, 40, 115, 48, 106, 86], ⟨37, true, (36039/250000)⟩⟩]
def state71 : List Endpoint := [⟨37, true, (36039/250000)⟩, ⟨47, true, (71561/500000)⟩, ⟨256, true, (2459/10000)⟩, ⟨456, true, (58209/200000)⟩, ⟨789, true, (178429/1000000)⟩, ⟨579, true, (219253/1000000)⟩, ⟨358, true, (163109/1000000)⟩, ⟨689, true, (26623/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 126, [76, 55, 105, 0, 16, 108, 89], ⟨347, true, (101917/1000000)⟩⟩, ⟨.polynomial 113, [39, 119, 77, 111, 78, 65, 101], ⟨578, true, (45047/250000)⟩⟩, ⟨.polynomial 114, [39, 120, 47, 112, 52, 66, 102], ⟨178, true, (189183/1000000)⟩⟩, ⟨.polynomial 33, [127, 8, 120, 43, 80, 109, 98], ⟨279, true, (1501/8000)⟩⟩, ⟨.polynomial 35, [21, 126, 6], ⟨25, true, (227919/500000)⟩⟩, ⟨.polynomial 100, [22, 32, 116], ⟨12, true, (322027/1000000)⟩⟩, ⟨.polynomial 101, [23, 32, 19], ⟨29, true, (167181/500000)⟩⟩, ⟨.polynomial 37, [7, 8, 6], ⟨34, true, (77839/200000)⟩⟩]
def state72 : List Endpoint := [⟨34, true, (77839/200000)⟩, ⟨29, true, (167181/500000)⟩, ⟨12, true, (322027/1000000)⟩, ⟨25, true, (227919/500000)⟩, ⟨279, true, (1501/8000)⟩, ⟨178, true, (189183/1000000)⟩, ⟨578, true, (45047/250000)⟩, ⟨347, true, (101917/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨34, true, (77839/200000)⟩, ⟨29, true, (167181/500000)⟩, ⟨12, true, (322027/1000000)⟩, ⟨25, true, (227919/500000)⟩, ⟨279, true, (1501/8000)⟩, ⟨178, true, (189183/1000000)⟩, ⟨578, true, (45047/250000)⟩, ⟨347, true, (101917/1000000)⟩, ⟨37, true, (36039/250000)⟩, ⟨47, true, (71561/500000)⟩, ⟨256, true, (2459/10000)⟩, ⟨456, true, (58209/200000)⟩, ⟨789, true, (178429/1000000)⟩, ⟨579, true, (219253/1000000)⟩, ⟨358, true, (163109/1000000)⟩, ⟨689, true, (26623/100000)⟩, ⟨168, true, (292411/1000000)⟩, ⟨167, true, (74757/500000)⟩, ⟨469, true, (283769/1000000)⟩, ⟨146, true, (63811/200000)⟩, ⟨136, true, (551/3125)⟩, ⟨269, true, (61731/500000)⟩, ⟨139, true, (12807/100000)⟩, ⟨148, true, (109161/1000000)⟩, ⟨48, true, (151323/1000000)⟩, ⟨26, true, (58469/500000)⟩, ⟨189, true, (49611/500000)⟩, ⟨59, true, (228403/1000000)⟩, ⟨345, true, (16009/100000)⟩, ⟨239, true, (37043/200000)⟩, ⟨69, true, (46981/500000)⟩, ⟨16, true, (112089/1000000)⟩, ⟨36, true, (29307/200000)⟩, ⟨368, true, (339973/1000000)⟩, ⟨135, true, (116037/250000)⟩, ⟨268, true, (350329/1000000)⟩, ⟨246, true, (197777/500000)⟩, ⟨245, true, (390369/1000000)⟩, ⟨58, true, (248989/500000)⟩, ⟨57, true, (97693/250000)⟩, ⟨28, true, (22483/62500)⟩, ⟨35, true, (175817/250000)⟩, ⟨267, true, (4753/31250)⟩, ⟨27, true, (5429/31250)⟩, ⟨378, true, (65661/500000)⟩, ⟨57, false, (583159/1000000)⟩, ⟨146, false, (265789/500000)⟩, ⟨157, true, (69537/250000)⟩, ⟨479, true, (1843/8000)⟩, ⟨147, true, (254977/1000000)⟩, ⟨179, true, (4289/40000)⟩, ⟨468, true, (120447/1000000)⟩, ⟨679, true, (45343/250000)⟩, ⟨369, true, (207991/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 34, 35, 36, 37, 39, 41, 44, 46, 50, 51, 57, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 74, 75, 76, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 38, [32, 30, 53], ⟨39, true, (56061/125000)⟩⟩, ⟨.polynomial 40, [96, 95, 12], ⟨45, true, (95409/200000)⟩⟩, ⟨.polynomial 121, [0, 66, 57], ⟨59, false, (122257/200000)⟩⟩, ⟨.polynomial 41, [98, 34, 22], ⟨14, true, (32759/62500)⟩⟩, ⟨.polynomial 42, [99, 34, 22], ⟨49, true, (470731/1000000)⟩⟩, ⟨.polynomial 102, [36, 97, 22], ⟨17, true, (354603/1000000)⟩⟩, ⟨.polynomial 45, [98, 36, 58], ⟨79, true, (184167/500000)⟩⟩, ⟨.polynomial 46, [98, 37, 22], ⟨89, true, (56649/125000)⟩⟩]
def state73 : List Endpoint := [⟨89, true, (56649/125000)⟩, ⟨79, true, (184167/500000)⟩, ⟨17, true, (354603/1000000)⟩, ⟨49, true, (470731/1000000)⟩, ⟨14, true, (32759/62500)⟩, ⟨59, false, (122257/200000)⟩, ⟨45, true, (95409/200000)⟩, ⟨39, true, (56061/125000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 49, [92, 90, 14], ⟨258, true, (91547/250000)⟩⟩, ⟨.polynomial 50, [91, 13, 21], ⟨289, true, (229527/500000)⟩⟩, ⟨.polynomial 122, [17, 89, 59], ⟨134, true, (224947/500000)⟩⟩, ⟨.polynomial 51, [18, 89, 59], ⟨349, true, (106323/250000)⟩⟩, ⟨.polynomial 52, [92, 90, 25], ⟨359, true, (405253/1000000)⟩⟩, ⟨.polynomial 55, [7, 84], ⟨127, true, (204371/1000000)⟩⟩, ⟨.polynomial 56, [1, 71], ⟨589, true, (26383/200000)⟩⟩, ⟨.polynomial 115, [26, 61], ⟨145, true, (13981/100000)⟩⟩]
def state74 : List Endpoint := [⟨145, true, (13981/100000)⟩, ⟨589, true, (26383/200000)⟩, ⟨127, true, (204371/1000000)⟩, ⟨359, true, (405253/1000000)⟩, ⟨349, true, (106323/250000)⟩, ⟨134, true, (224947/500000)⟩, ⟨289, true, (229527/500000)⟩, ⟨258, true, (91547/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 57, [18], ⟨15, true, (322027/1000000)⟩⟩, ⟨.polynomial 105, [45], ⟨135, false, (83991/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [89, 101, 49, 43, 59, 107, 52], ⟨356, true, (209997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [90, 102, 50, 44, 27, 107, 98], ⟨367, true, (103977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [91, 103, 51, 45, 19, 49, 42], ⟨369, true, (52901/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [92, 104, 52, 46, 60, 105, 68], ⟨567, true, (4137/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [93, 105, 53, 47, 60, 13, 97], ⟨568, true, (78629/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [94, 106, 54, 48, 16, 27, 73], ⟨679, true, (92023/500000)⟩⟩]
def state75 : List Endpoint := [⟨679, true, (92023/500000)⟩, ⟨568, true, (78629/250000)⟩, ⟨567, true, (4137/20000)⟩, ⟨369, true, (52901/250000)⟩, ⟨367, true, (103977/1000000)⟩, ⟨356, true, (209997/500000)⟩, ⟨135, false, (83991/100000)⟩, ⟨15, true, (322027/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [95, 107, 55, 49, 16, 14, 50], ⟨689, true, (268237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [95, 107, 115, 68, 23, 62, 102], ⟨457, true, (205667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [96, 108, 116, 69, 121, 62, 77], ⟨467, true, (75751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [95, 8, 121, 59, 51, 108, 104], ⟨468, true, (60473/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 9, 122, 60, 121, 50, 102], ⟨169, true, (96721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [97, 109, 68, 37, 53, 110, 106], ⟨478, true, (24797/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [98, 110, 69, 38, 123, 52, 104], ⟨179, true, (21727/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [98, 75, 121, 39, 27, 20, 54], ⟨147, true, (51979/200000)⟩⟩]
def state76 : List Endpoint := [⟨147, true, (51979/200000)⟩, ⟨179, true, (21727/200000)⟩, ⟨478, true, (24797/250000)⟩, ⟨169, true, (96721/1000000)⟩, ⟨468, true, (60473/500000)⟩, ⟨467, true, (75751/500000)⟩, ⟨457, true, (205667/1000000)⟩, ⟨689, true, (268237/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨147, true, (51979/200000)⟩, ⟨179, true, (21727/200000)⟩, ⟨478, true, (24797/250000)⟩, ⟨169, true, (96721/1000000)⟩, ⟨468, true, (60473/500000)⟩, ⟨467, true, (75751/500000)⟩, ⟨457, true, (205667/1000000)⟩, ⟨689, true, (268237/1000000)⟩, ⟨679, true, (92023/500000)⟩, ⟨568, true, (78629/250000)⟩, ⟨567, true, (4137/20000)⟩, ⟨369, true, (52901/250000)⟩, ⟨367, true, (103977/1000000)⟩, ⟨135, false, (83991/100000)⟩, ⟨15, true, (322027/1000000)⟩, ⟨145, true, (13981/100000)⟩, ⟨589, true, (26383/200000)⟩, ⟨127, true, (204371/1000000)⟩, ⟨359, true, (405253/1000000)⟩, ⟨349, true, (106323/250000)⟩, ⟨289, true, (229527/500000)⟩, ⟨79, true, (184167/500000)⟩, ⟨49, true, (470731/1000000)⟩, ⟨14, true, (32759/62500)⟩, ⟨59, false, (122257/200000)⟩, ⟨45, true, (95409/200000)⟩, ⟨34, true, (77839/200000)⟩, ⟨29, true, (167181/500000)⟩, ⟨25, true, (227919/500000)⟩, ⟨279, true, (1501/8000)⟩, ⟨178, true, (189183/1000000)⟩, ⟨347, true, (101917/1000000)⟩, ⟨37, true, (36039/250000)⟩, ⟨47, true, (71561/500000)⟩, ⟨256, true, (2459/10000)⟩, ⟨456, true, (58209/200000)⟩, ⟨789, true, (178429/1000000)⟩, ⟨358, true, (163109/1000000)⟩, ⟨168, true, (292411/1000000)⟩, ⟨469, true, (283769/1000000)⟩, ⟨146, true, (63811/200000)⟩, ⟨136, true, (551/3125)⟩, ⟨269, true, (61731/500000)⟩, ⟨26, true, (58469/500000)⟩, ⟨59, true, (228403/1000000)⟩, ⟨368, true, (339973/1000000)⟩, ⟨135, true, (116037/250000)⟩, ⟨268, true, (350329/1000000)⟩, ⟨28, true, (22483/62500)⟩, ⟨35, true, (175817/250000)⟩, ⟨267, true, (4753/31250)⟩, ⟨378, true, (65661/500000)⟩, ⟨57, false, (583159/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 28, 29, 30, 32, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 50, 51, 52, 53, 57, 59, 65, 66, 67, 72, 73, 74, 76, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [66, 51, 89, 32, 22, 19, 75], ⟨479, true, (46761/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [67, 52, 90, 33, 15, 47, 75], ⟨157, true, (139877/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [67, 37, 95, 96, 28, 51], ⟨36, true, (29449/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [68, 38, 96, 97, 26, 17], ⟨16, true, (114049/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [69, 39, 97, 98, 68, 19], ⟨146, false, (106233/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [69, 45, 1, 99, 94, 7, 35], ⟨678, true, (13227/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,9, true⟩, [58, 16, 97, 99, 50, 27], ⟨69, true, (19033/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [59, 17, 98, 100, 102, 95, 94], ⟨236, true, (61331/500000)⟩⟩]
def state77 : List Endpoint := [⟨236, true, (61331/500000)⟩, ⟨69, true, (19033/200000)⟩, ⟨678, true, (13227/125000)⟩, ⟨146, false, (106233/200000)⟩, ⟨16, true, (114049/1000000)⟩, ⟨36, true, (29449/200000)⟩, ⟨157, true, (139877/500000)⟩, ⟨479, true, (46761/200000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [68, 8, 25, 93, 79, 73, 22], ⟨57, false, (29131/50000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 0,4, false⟩, [62, 14, 59, 94, 81, 103], ⟨47, false, (98059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [63, 15, 60, 95, 96, 90, 55], ⟨378, true, (131473/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [67, 47, 88, 0, 106, 59, 38], ⟨27, true, (174939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [68, 48, 89, 1, 4, 59, 54], ⟨267, true, (153499/1000000)⟩⟩, ⟨.polynomial 60, [104, 25], ⟨35, true, (703827/1000000)⟩⟩, ⟨.polynomial 61, [2, 47, 99], ⟨24, true, (411061/1000000)⟩⟩, ⟨.polynomial 0, [58, 11, 97], ⟨12, true, (323987/1000000)⟩⟩]
def state78 : List Endpoint := [⟨12, true, (323987/1000000)⟩, ⟨24, true, (411061/1000000)⟩, ⟨35, true, (703827/1000000)⟩, ⟨267, true, (153499/1000000)⟩, ⟨27, true, (174939/1000000)⟩, ⟨378, true, (131473/1000000)⟩, ⟨47, false, (98059/250000)⟩, ⟨57, false, (29131/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 62, [4, 105, 97], ⟨28, true, (360939/1000000)⟩⟩, ⟨.polynomial 127, [60, 10, 59], ⟨29, true, (67113/200000)⟩⟩, ⟨.polynomial 64, [15, 14, 59], ⟨13, true, (218807/500000)⟩⟩, ⟨.polynomial 65, [51, 108, 8], ⟨38, true, (368629/1000000)⟩⟩, ⟨.polynomial 66, [17, 13, 31], ⟨39, true, (227007/500000)⟩⟩, ⟨.polynomial 107, [115, 17, 61], ⟨14, true, (65763/125000)⟩⟩, ⟨.polynomial 67, [116, 15, 61], ⟨49, true, (235967/500000)⟩⟩, ⟨.polynomial 68, [116, 114, 33], ⟨57, true, (7857/20000)⟩⟩]
def state79 : List Endpoint := [⟨57, true, (7857/20000)⟩, ⟨49, true, (235967/500000)⟩, ⟨14, true, (65763/125000)⟩, ⟨39, true, (227007/500000)⟩, ⟨38, true, (368629/1000000)⟩, ⟨13, true, (218807/500000)⟩, ⟨29, true, (67113/200000)⟩, ⟨28, true, (360939/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 69, [117, 114, 33], ⟨58, true, (125129/250000)⟩⟩, ⟨.polynomial 116, [21, 115, 63], ⟨18, true, (24973/50000)⟩⟩, ⟨.polynomial 70, [117, 19, 34], ⟨79, true, (372211/1000000)⟩⟩, ⟨.polynomial 71, [117, 20, 34], ⟨89, true, (228201/500000)⟩⟩, ⟨.polynomial 72, [113, 111, 34], ⟨245, true, (391667/1000000)⟩⟩, ⟨.polynomial 108, [114, 46, 29], ⟨124, true, (278633/500000)⟩⟩, ⟨.polynomial 73, [115, 17, 35], ⟨246, true, (398001/1000000)⟩⟩, ⟨.polynomial 74, [116, 60, 30], ⟨249, true, (51443/100000)⟩⟩]
def state80 : List Endpoint := [⟨249, true, (51443/100000)⟩, ⟨246, true, (398001/1000000)⟩, ⟨124, true, (278633/500000)⟩, ⟨245, true, (391667/1000000)⟩, ⟨89, true, (228201/500000)⟩, ⟨79, true, (372211/1000000)⟩, ⟨18, true, (24973/50000)⟩, ⟨58, true, (125129/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 75, [49, 113, 62], ⟨128, true, (243277/500000)⟩⟩, ⟨.polynomial 76, [20, 114, 27], ⟨268, true, (70463/200000)⟩⟩, ⟨.polynomial 119, [65, 112, 34], ⟨134, true, (113703/250000)⟩⟩, ⟨.polynomial 78, [114, 113, 33], ⟨135, true, (232877/500000)⟩⟩, ⟨.polynomial 80, [114, 25, 66], ⟨138, true, (51707/125000)⟩⟩, ⟨.polynomial 81, [49, 26, 31], ⟨368, true, (170633/500000)⟩⟩, ⟨.polynomial 128, [27, 115, 74], ⟨389, true, (201451/500000)⟩⟩, ⟨.polynomial 4, [65, 132, 25, 133, 104], ⟨36, true, (3683/25000)⟩⟩]
def state81 : List Endpoint := [⟨36, true, (3683/25000)⟩, ⟨389, true, (201451/500000)⟩, ⟨368, true, (170633/500000)⟩, ⟨138, true, (51707/125000)⟩, ⟨135, true, (232877/500000)⟩, ⟨134, true, (113703/250000)⟩, ⟨268, true, (70463/200000)⟩, ⟨128, true, (243277/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨36, true, (3683/25000)⟩, ⟨389, true, (201451/500000)⟩, ⟨368, true, (170633/500000)⟩, ⟨138, true, (51707/125000)⟩, ⟨135, true, (232877/500000)⟩, ⟨134, true, (113703/250000)⟩, ⟨268, true, (70463/200000)⟩, ⟨128, true, (243277/500000)⟩, ⟨249, true, (51443/100000)⟩, ⟨246, true, (398001/1000000)⟩, ⟨124, true, (278633/500000)⟩, ⟨245, true, (391667/1000000)⟩, ⟨89, true, (228201/500000)⟩, ⟨79, true, (372211/1000000)⟩, ⟨18, true, (24973/50000)⟩, ⟨58, true, (125129/250000)⟩, ⟨57, true, (7857/20000)⟩, ⟨49, true, (235967/500000)⟩, ⟨14, true, (65763/125000)⟩, ⟨39, true, (227007/500000)⟩, ⟨38, true, (368629/1000000)⟩, ⟨13, true, (218807/500000)⟩, ⟨29, true, (67113/200000)⟩, ⟨28, true, (360939/1000000)⟩, ⟨12, true, (323987/1000000)⟩, ⟨24, true, (411061/1000000)⟩, ⟨35, true, (703827/1000000)⟩, ⟨267, true, (153499/1000000)⟩, ⟨27, true, (174939/1000000)⟩, ⟨378, true, (131473/1000000)⟩, ⟨47, false, (98059/250000)⟩, ⟨57, false, (29131/50000)⟩, ⟨236, true, (61331/500000)⟩, ⟨146, false, (106233/200000)⟩, ⟨157, true, (139877/500000)⟩, ⟨479, true, (46761/200000)⟩, ⟨147, true, (51979/200000)⟩, ⟨179, true, (21727/200000)⟩, ⟨478, true, (24797/250000)⟩, ⟨169, true, (96721/1000000)⟩, ⟨468, true, (60473/500000)⟩, ⟨679, true, (92023/500000)⟩, ⟨369, true, (52901/250000)⟩, ⟨135, false, (83991/100000)⟩, ⟨15, true, (322027/1000000)⟩, ⟨145, true, (13981/100000)⟩, ⟨589, true, (26383/200000)⟩, ⟨127, true, (204371/1000000)⟩, ⟨359, true, (405253/1000000)⟩, ⟨289, true, (229527/500000)⟩, ⟨59, false, (122257/200000)⟩, ⟨45, true, (95409/200000)⟩, ⟨25, true, (227919/500000)⟩, ⟨37, true, (36039/250000)⟩, ⟨256, true, (2459/10000)⟩, ⟨358, true, (163109/1000000)⟩, ⟨59, true, (228403/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 48, 51, 53, 54, 55, 56, 57, 58, 60, 64, 65, 68, 72, 74, 77, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 109, [18, 96, 97, 44, 69], ⟨16, true, (114313/1000000)⟩⟩, ⟨.polynomial 123, [97, 14, 57, 95, 32], ⟨69, true, (1498/15625)⟩⟩, ⟨.polynomial 83, [100, 6, 23, 93, 73], ⟨123, true, (188717/1000000)⟩⟩, ⟨.polynomial 84, [101, 51, 22, 94, 74], ⟨239, true, (93759/500000)⟩⟩, ⟨.polynomial 110, [56, 8, 48, 95, 75], ⟨125, true, (34473/100000)⟩⟩, ⟨.polynomial 86, [31, 84, 56, 60, 70], ⟨345, true, (163453/1000000)⟩⟩, ⟨.polynomial 9, [32, 83, 50, 54, 49], ⟨59, true, (58327/250000)⟩⟩, ⟨.polynomial 129, [25, 84, 102, 52, 73], ⟨149, true, (46917/500000)⟩⟩]
def state82 : List Endpoint := [⟨149, true, (46917/500000)⟩, ⟨59, true, (58327/250000)⟩, ⟨345, true, (163453/1000000)⟩, ⟨125, true, (34473/100000)⟩, ⟨239, true, (93759/500000)⟩, ⟨123, true, (188717/1000000)⟩, ⟨69, true, (1498/15625)⟩, ⟨16, true, (114313/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 117, [22, 85, 103, 86, 74], ⟨189, true, (100593/1000000)⟩⟩, ⟨.polynomial 87, [19, 48, 94, 1, 42], ⟨129, true, (58951/500000)⟩⟩, ⟨.polynomial 111, [107, 64, 106, 19, 69], ⟨26, true, (23763/200000)⟩⟩, ⟨.polynomial 12, [31, 90, 26, 94, 73], ⟨48, true, (19031/125000)⟩⟩, ⟨.polynomial 88, [95, 90, 15, 91, 74], ⟨148, true, (5501/50000)⟩⟩, ⟨.polynomial 130, [96, 59, 14, 92, 75], ⟨489, true, (23421/250000)⟩⟩, ⟨.polynomial 124, [33, 91, 109, 62, 64], ⟨139, true, (130727/1000000)⟩⟩, ⟨.polynomial 89, [100, 32, 54, 40, 5, 112, 83], ⟨269, true, (2513/20000)⟩⟩]
def state83 : List Endpoint := [⟨269, true, (2513/20000)⟩, ⟨139, true, (130727/1000000)⟩, ⟨489, true, (23421/250000)⟩, ⟨148, true, (5501/50000)⟩, ⟨48, true, (19031/125000)⟩, ⟨26, true, (23763/200000)⟩, ⟨129, true, (58951/500000)⟩, ⟨189, true, (100593/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 13, [13, 112, 101, 42, 48, 60, 91], ⟨136, true, (88773/500000)⟩⟩, ⟨.polynomial 90, [27, 113, 102, 68, 26, 61, 92], ⟨146, true, (81289/250000)⟩⟩, ⟨.polynomial 91, [27, 11, 2, 69, 26, 114, 93], ⟨469, true, (290781/1000000)⟩⟩, ⟨.polynomial 92, [104, 35, 46, 63, 66, 115, 94], ⟨167, true, (152133/1000000)⟩⟩, ⟨.polynomial 93, [105, 35, 26, 64, 27, 116, 95], ⟨168, true, (297467/1000000)⟩⟩, ⟨.polynomial 94, [27, 14, 70, 117, 5, 36, 96], ⟨689, true, (17009/62500)⟩⟩, ⟨.polynomial 112, [16, 114, 101, 75, 105, 38, 52], ⟨358, true, (519/3125)⟩⟩, ⟨.polynomial 19, [105, 35, 103, 38, 71, 115, 93], ⟨579, true, (110781/500000)⟩⟩]
def state84 : List Endpoint := [⟨579, true, (110781/500000)⟩, ⟨358, true, (519/3125)⟩, ⟨689, true, (17009/62500)⟩, ⟨168, true, (297467/1000000)⟩, ⟨167, true, (152133/1000000)⟩, ⟨469, true, (290781/1000000)⟩, ⟨146, true, (81289/250000)⟩, ⟨136, true, (88773/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 24, [75, 109, 120, 34, 121, 19, 98], ⟨456, true, (295913/1000000)⟩⟩, ⟨.polynomial 120, [76, 110, 70, 14, 69, 34, 93], ⟨256, true, (25119/100000)⟩⟩, ⟨.polynomial 97, [64, 47, 118, 31, 14, 107, 87], ⟨47, true, (18091/125000)⟩⟩, ⟨.polynomial 125, [51, 56, 41, 117, 50, 108, 90], ⟨37, true, (36521/250000)⟩⟩, ⟨.polynomial 126, [79, 57, 107, 0, 16, 110, 93], ⟨347, true, (10321/100000)⟩⟩, ⟨.polynomial 113, [40, 121, 80, 113, 81, 67, 105], ⟨578, true, (91307/500000)⟩⟩, ⟨.polynomial 114, [40, 122, 48, 114, 54, 68, 106], ⟨178, true, (12037/62500)⟩⟩, ⟨.polynomial 131, [39, 123, 48, 115, 53, 69, 107], ⟨789, true, (90591/500000)⟩⟩]
def state85 : List Endpoint := [⟨789, true, (90591/500000)⟩, ⟨178, true, (12037/62500)⟩, ⟨578, true, (91307/500000)⟩, ⟨347, true, (10321/100000)⟩, ⟨37, true, (36521/250000)⟩, ⟨47, true, (18091/125000)⟩, ⟨256, true, (25119/100000)⟩, ⟨456, true, (295913/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨789, true, (90591/500000)⟩, ⟨178, true, (12037/62500)⟩, ⟨578, true, (91307/500000)⟩, ⟨347, true, (10321/100000)⟩, ⟨37, true, (36521/250000)⟩, ⟨47, true, (18091/125000)⟩, ⟨256, true, (25119/100000)⟩, ⟨456, true, (295913/1000000)⟩, ⟨579, true, (110781/500000)⟩, ⟨358, true, (519/3125)⟩, ⟨689, true, (17009/62500)⟩, ⟨168, true, (297467/1000000)⟩, ⟨167, true, (152133/1000000)⟩, ⟨469, true, (290781/1000000)⟩, ⟨146, true, (81289/250000)⟩, ⟨136, true, (88773/500000)⟩, ⟨269, true, (2513/20000)⟩, ⟨139, true, (130727/1000000)⟩, ⟨489, true, (23421/250000)⟩, ⟨148, true, (5501/50000)⟩, ⟨48, true, (19031/125000)⟩, ⟨26, true, (23763/200000)⟩, ⟨189, true, (100593/1000000)⟩, ⟨59, true, (58327/250000)⟩, ⟨345, true, (163453/1000000)⟩, ⟨239, true, (93759/500000)⟩, ⟨69, true, (1498/15625)⟩, ⟨16, true, (114313/1000000)⟩, ⟨36, true, (3683/25000)⟩, ⟨368, true, (170633/500000)⟩, ⟨135, true, (232877/500000)⟩, ⟨268, true, (70463/200000)⟩, ⟨246, true, (398001/1000000)⟩, ⟨245, true, (391667/1000000)⟩, ⟨79, true, (372211/1000000)⟩, ⟨58, true, (125129/250000)⟩, ⟨57, true, (7857/20000)⟩, ⟨28, true, (360939/1000000)⟩, ⟨35, true, (703827/1000000)⟩, ⟨267, true, (153499/1000000)⟩, ⟨27, true, (174939/1000000)⟩, ⟨378, true, (131473/1000000)⟩, ⟨57, false, (29131/50000)⟩, ⟨146, false, (106233/200000)⟩, ⟨157, true, (139877/500000)⟩, ⟨479, true, (46761/200000)⟩, ⟨147, true, (51979/200000)⟩, ⟨179, true, (21727/200000)⟩, ⟨468, true, (60473/500000)⟩, ⟨679, true, (92023/500000)⟩, ⟨369, true, (52901/250000)⟩, ⟨25, true, (227919/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 30, 31, 32, 34, 36, 38, 41, 43, 45, 47, 48, 55, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 72, 73, 74, 84, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 33, [93, 8, 86, 34, 51, 75, 66], ⟨279, true, (38071/200000)⟩⟩, ⟨.polynomial 35, [22, 92, 7], ⟨25, true, (92601/200000)⟩⟩, ⟨.polynomial 100, [23, 29, 82], ⟨12, true, (20383/62500)⟩⟩, ⟨.polynomial 101, [24, 29, 19], ⟨29, true, (340337/1000000)⟩⟩, ⟨.polynomial 37, [8, 9, 7], ⟨34, true, (197011/500000)⟩⟩, ⟨.polynomial 38, [33, 31, 55], ⟨39, true, (113699/250000)⟩⟩, ⟨.polynomial 40, [98, 97, 13], ⟨45, true, (481913/1000000)⟩⟩, ⟨.polynomial 121, [0, 69, 60], ⟨59, false, (606417/1000000)⟩⟩]
def state86 : List Endpoint := [⟨59, false, (606417/1000000)⟩, ⟨45, true, (481913/1000000)⟩, ⟨39, true, (113699/250000)⟩, ⟨34, true, (197011/500000)⟩, ⟨29, true, (340337/1000000)⟩, ⟨12, true, (20383/62500)⟩, ⟨25, true, (92601/200000)⟩, ⟨279, true, (38071/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 41, [100, 35, 22], ⟨14, true, (532469/1000000)⟩⟩, ⟨.polynomial 42, [101, 35, 22], ⟨49, true, (479653/1000000)⟩⟩, ⟨.polynomial 102, [37, 99, 22], ⟨17, true, (179723/500000)⟩⟩, ⟨.polynomial 45, [100, 37, 60], ⟨79, true, (186459/500000)⟩⟩, ⟨.polynomial 46, [100, 38, 22], ⟨89, true, (57627/125000)⟩⟩, ⟨.polynomial 49, [94, 92, 15], ⟨258, true, (184307/500000)⟩⟩, ⟨.polynomial 50, [93, 13, 14], ⟨289, true, (464537/1000000)⟩⟩, ⟨.polynomial 122, [18, 91, 61], ⟨134, true, (91221/200000)⟩⟩]
def state87 : List Endpoint := [⟨134, true, (91221/200000)⟩, ⟨289, true, (464537/1000000)⟩, ⟨258, true, (184307/500000)⟩, ⟨89, true, (57627/125000)⟩, ⟨79, true, (186459/500000)⟩, ⟨17, true, (179723/500000)⟩, ⟨49, true, (479653/1000000)⟩, ⟨14, true, (532469/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 51, [19, 91, 61], ⟨349, true, (86003/200000)⟩⟩, ⟨.polynomial 52, [94, 92, 25], ⟨359, true, (203781/500000)⟩⟩, ⟨.polynomial 55, [7, 87], ⟨127, true, (103581/500000)⟩⟩, ⟨.polynomial 132, [12, 61], ⟨457, true, (207453/1000000)⟩⟩, ⟨.polynomial 56, [2, 75], ⟨589, true, (66333/500000)⟩⟩, ⟨.polynomial 115, [28, 64], ⟨145, true, (35567/250000)⟩⟩, ⟨.polynomial 57, [19], ⟨15, true, (20383/62500)⟩⟩, ⟨.polynomial 105, [47], ⟨135, false, (836547/1000000)⟩⟩]
def state88 : List Endpoint := [⟨135, false, (836547/1000000)⟩, ⟨15, true, (20383/62500)⟩, ⟨145, true, (35567/250000)⟩, ⟨589, true, (66333/500000)⟩, ⟨457, true, (207453/1000000)⟩, ⟨127, true, (103581/500000)⟩, ⟨359, true, (203781/500000)⟩, ⟨349, true, (86003/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [93, 104, 51, 45, 62, 110, 54], ⟨356, true, (105339/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [94, 105, 52, 46, 19, 50, 42], ⟨369, true, (53811/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [95, 106, 53, 47, 62, 107, 70], ⟨567, true, (104269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [96, 107, 54, 48, 62, 13, 100], ⟨568, true, (316479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [97, 108, 55, 49, 16, 27, 75], ⟨679, true, (93449/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [98, 109, 56, 50, 16, 14, 51], ⟨689, true, (68481/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [98, 109, 117, 70, 122, 62, 78], ⟨467, true, (152121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [98, 47, 57, 52, 35, 116, 106], ⟨367, true, (26147/250000)⟩⟩]
def state89 : List Endpoint := [⟨367, true, (26147/250000)⟩, ⟨467, true, (152121/1000000)⟩, ⟨689, true, (68481/250000)⟩, ⟨679, true, (93449/500000)⟩, ⟨568, true, (316479/1000000)⟩, ⟨567, true, (104269/500000)⟩, ⟨369, true, (53811/250000)⟩, ⟨356, true, (105339/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [98, 7, 123, 60, 52, 110, 106], ⟨468, true, (60741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [99, 8, 124, 61, 123, 50, 105], ⟨169, true, (97003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [100, 111, 70, 38, 54, 112, 108], ⟨478, true, (49643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [101, 112, 71, 39, 125, 52, 107], ⟨179, true, (109909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [101, 77, 123, 40, 27, 20, 55], ⟨147, true, (263451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [102, 78, 124, 41, 27, 20, 55], ⟨479, true, (11857/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [103, 79, 125, 42, 15, 68, 111], ⟨157, true, (140493/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [103, 46, 130, 131, 34, 77], ⟨36, true, (14797/100000)⟩⟩]
def state90 : List Endpoint := [⟨36, true, (14797/100000)⟩, ⟨157, true, (140493/500000)⟩, ⟨479, true, (11857/50000)⟩, ⟨147, true, (263451/1000000)⟩, ⟨179, true, (109909/1000000)⟩, ⟨478, true, (49643/500000)⟩, ⟨169, true, (97003/1000000)⟩, ⟨468, true, (60741/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨36, true, (14797/100000)⟩, ⟨157, true, (140493/500000)⟩, ⟨479, true, (11857/50000)⟩, ⟨147, true, (263451/1000000)⟩, ⟨179, true, (109909/1000000)⟩, ⟨478, true, (49643/500000)⟩, ⟨169, true, (97003/1000000)⟩, ⟨468, true, (60741/500000)⟩, ⟨367, true, (26147/250000)⟩, ⟨467, true, (152121/1000000)⟩, ⟨689, true, (68481/250000)⟩, ⟨679, true, (93449/500000)⟩, ⟨568, true, (316479/1000000)⟩, ⟨567, true, (104269/500000)⟩, ⟨369, true, (53811/250000)⟩, ⟨135, false, (836547/1000000)⟩, ⟨15, true, (20383/62500)⟩, ⟨145, true, (35567/250000)⟩, ⟨589, true, (66333/500000)⟩, ⟨457, true, (207453/1000000)⟩, ⟨127, true, (103581/500000)⟩, ⟨359, true, (203781/500000)⟩, ⟨289, true, (464537/1000000)⟩, ⟨79, true, (186459/500000)⟩, ⟨14, true, (532469/1000000)⟩, ⟨59, false, (606417/1000000)⟩, ⟨45, true, (481913/1000000)⟩, ⟨34, true, (197011/500000)⟩, ⟨29, true, (340337/1000000)⟩, ⟨25, true, (92601/200000)⟩, ⟨279, true, (38071/200000)⟩, ⟨789, true, (90591/500000)⟩, ⟨178, true, (12037/62500)⟩, ⟨347, true, (10321/100000)⟩, ⟨37, true, (36521/250000)⟩, ⟨47, true, (18091/125000)⟩, ⟨256, true, (25119/100000)⟩, ⟨456, true, (295913/1000000)⟩, ⟨358, true, (519/3125)⟩, ⟨168, true, (297467/1000000)⟩, ⟨469, true, (290781/1000000)⟩, ⟨146, true, (81289/250000)⟩, ⟨136, true, (88773/500000)⟩, ⟨269, true, (2513/20000)⟩, ⟨26, true, (23763/200000)⟩, ⟨59, true, (58327/250000)⟩, ⟨368, true, (170633/500000)⟩, ⟨268, true, (70463/200000)⟩, ⟨245, true, (391667/1000000)⟩, ⟨28, true, (360939/1000000)⟩, ⟨267, true, (153499/1000000)⟩, ⟨57, false, (29131/50000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 28, 31, 32, 33, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 56, 61, 63, 69, 71, 73, 77, 79, 82, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [62, 37, 89, 90, 24, 16], ⟨16, true, (115723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,5, true⟩, [63, 38, 90, 91, 69, 49], ⟨256, false, (451211/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [64, 39, 91, 92, 63, 19], ⟨146, false, (265417/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [64, 44, 2, 93, 88, 8, 35], ⟨678, true, (53133/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,9, true⟩, [55, 17, 91, 93, 49, 27], ⟨69, true, (1512/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [56, 18, 92, 94, 96, 89, 88], ⟨236, true, (12269/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [64, 9, 26, 87, 74, 68, 22], ⟨57, false, (116437/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [59, 16, 57, 88, 89, 83, 53], ⟨378, true, (65837/500000)⟩⟩]
def state91 : List Endpoint := [⟨378, true, (65837/500000)⟩, ⟨57, false, (116437/200000)⟩, ⟨236, true, (12269/100000)⟩, ⟨69, true, (1512/15625)⟩, ⟨678, true, (53133/500000)⟩, ⟨146, false, (265417/500000)⟩, ⟨256, false, (451211/1000000)⟩, ⟨16, true, (115723/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [62, 39, 81, 0, 99, 57, 36], ⟨27, true, (176313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [63, 40, 82, 1, 3, 56, 52], ⟨267, true, (38551/250000)⟩⟩, ⟨.polynomial 60, [97, 18], ⟨35, true, (352219/500000)⟩⟩, ⟨.polynomial 61, [2, 46, 92], ⟨24, true, (414041/1000000)⟩⟩, ⟨.polynomial 0, [56, 11, 90], ⟨12, true, (163769/500000)⟩⟩, ⟨.polynomial 62, [4, 98, 90], ⟨28, true, (362313/1000000)⟩⟩, ⟨.polynomial 127, [58, 9, 57], ⟨29, true, (341233/1000000)⟩⟩, ⟨.polynomial 64, [15, 14, 57], ⟨13, true, (441239/1000000)⟩⟩]
def state92 : List Endpoint := [⟨13, true, (441239/1000000)⟩, ⟨29, true, (341233/1000000)⟩, ⟨28, true, (362313/1000000)⟩, ⟨12, true, (163769/500000)⟩, ⟨24, true, (414041/1000000)⟩, ⟨35, true, (352219/500000)⟩, ⟨267, true, (38551/250000)⟩, ⟨27, true, (176313/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 65, [50, 101, 8], ⟨38, true, (185379/500000)⟩⟩, ⟨.polynomial 66, [17, 12, 31], ⟨39, true, (229991/500000)⟩⟩, ⟨.polynomial 107, [108, 17, 59], ⟨14, true, (533879/1000000)⟩⟩, ⟨.polynomial 67, [109, 14, 59], ⟨49, true, (480549/1000000)⟩⟩, ⟨.polynomial 68, [109, 107, 33], ⟨57, true, (197269/500000)⟩⟩, ⟨.polynomial 69, [110, 107, 33], ⟨58, true, (502479/1000000)⟩⟩, ⟨.polynomial 116, [21, 108, 61], ⟨18, true, (50619/100000)⟩⟩, ⟨.polynomial 70, [110, 18, 34], ⟨79, true, (188333/500000)⟩⟩]
def state93 : List Endpoint := [⟨79, true, (188333/500000)⟩, ⟨18, true, (50619/100000)⟩, ⟨58, true, (502479/1000000)⟩, ⟨57, true, (197269/500000)⟩, ⟨49, true, (480549/1000000)⟩, ⟨14, true, (533879/1000000)⟩, ⟨39, true, (229991/500000)⟩, ⟨38, true, (185379/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 71, [110, 19, 34], ⟨89, true, (115923/250000)⟩⟩, ⟨.polynomial 72, [106, 104, 44], ⟨245, true, (393453/1000000)⟩⟩, ⟨.polynomial 108, [107, 46, 29], ⟨124, true, (563613/1000000)⟩⟩, ⟨.polynomial 73, [108, 17, 36], ⟨246, true, (15973/40000)⟩⟩, ⟨.polynomial 74, [109, 58, 30], ⟨249, true, (104099/200000)⟩⟩, ⟨.polynomial 75, [49, 106, 61], ⟨128, true, (246377/500000)⟩⟩, ⟨.polynomial 76, [20, 107, 26], ⟨268, true, (35347/100000)⟩⟩, ⟨.polynomial 119, [64, 105, 34], ⟨134, true, (459661/1000000)⟩⟩]
def state94 : List Endpoint := [⟨134, true, (459661/1000000)⟩, ⟨268, true, (35347/100000)⟩, ⟨128, true, (246377/500000)⟩, ⟨249, true, (104099/200000)⟩, ⟨246, true, (15973/40000)⟩, ⟨124, true, (563613/1000000)⟩, ⟨245, true, (393453/1000000)⟩, ⟨89, true, (115923/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 78, [107, 106, 33], ⟨135, true, (233493/500000)⟩⟩, ⟨.polynomial 80, [107, 25, 65], ⟨138, true, (208633/500000)⟩⟩, ⟨.polynomial 81, [42, 26, 30], ⟨368, true, (5352/15625)⟩⟩, ⟨.polynomial 128, [27, 108, 66], ⟨389, true, (12683/31250)⟩⟩, ⟨.polynomial 4, [63, 125, 25, 126, 98], ⟨36, true, (148053/1000000)⟩⟩, ⟨.polynomial 109, [18, 126, 127, 53, 99], ⟨16, true, (115913/1000000)⟩⟩, ⟨.polynomial 123, [127, 14, 83, 125, 31], ⟨69, true, (97439/1000000)⟩⟩, ⟨.polynomial 83, [130, 6, 23, 123, 103], ⟨123, true, (190001/1000000)⟩⟩]
def state95 : List Endpoint := [⟨123, true, (190001/1000000)⟩, ⟨69, true, (97439/1000000)⟩, ⟨16, true, (115913/1000000)⟩, ⟨36, true, (148053/1000000)⟩, ⟨389, true, (12683/31250)⟩, ⟨368, true, (5352/15625)⟩, ⟨138, true, (208633/500000)⟩, ⟨135, true, (233493/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨123, true, (190001/1000000)⟩, ⟨69, true, (97439/1000000)⟩, ⟨16, true, (115913/1000000)⟩, ⟨36, true, (148053/1000000)⟩, ⟨389, true, (12683/31250)⟩, ⟨368, true, (5352/15625)⟩, ⟨138, true, (208633/500000)⟩, ⟨135, true, (233493/500000)⟩, ⟨134, true, (459661/1000000)⟩, ⟨268, true, (35347/100000)⟩, ⟨128, true, (246377/500000)⟩, ⟨249, true, (104099/200000)⟩, ⟨246, true, (15973/40000)⟩, ⟨124, true, (563613/1000000)⟩, ⟨245, true, (393453/1000000)⟩, ⟨89, true, (115923/250000)⟩, ⟨79, true, (188333/500000)⟩, ⟨18, true, (50619/100000)⟩, ⟨58, true, (502479/1000000)⟩, ⟨57, true, (197269/500000)⟩, ⟨49, true, (480549/1000000)⟩, ⟨14, true, (533879/1000000)⟩, ⟨39, true, (229991/500000)⟩, ⟨38, true, (185379/500000)⟩, ⟨13, true, (441239/1000000)⟩, ⟨29, true, (341233/1000000)⟩, ⟨28, true, (362313/1000000)⟩, ⟨12, true, (163769/500000)⟩, ⟨24, true, (414041/1000000)⟩, ⟨35, true, (352219/500000)⟩, ⟨267, true, (38551/250000)⟩, ⟨27, true, (176313/1000000)⟩, ⟨378, true, (65837/500000)⟩, ⟨57, false, (116437/200000)⟩, ⟨236, true, (12269/100000)⟩, ⟨146, false, (265417/500000)⟩, ⟨256, false, (451211/1000000)⟩, ⟨157, true, (140493/500000)⟩, ⟨479, true, (11857/50000)⟩, ⟨147, true, (263451/1000000)⟩, ⟨179, true, (109909/1000000)⟩, ⟨478, true, (49643/500000)⟩, ⟨169, true, (97003/1000000)⟩, ⟨468, true, (60741/500000)⟩, ⟨679, true, (93449/500000)⟩, ⟨135, false, (836547/1000000)⟩, ⟨15, true, (20383/62500)⟩, ⟨145, true, (35567/250000)⟩, ⟨589, true, (66333/500000)⟩, ⟨127, true, (103581/500000)⟩, ⟨359, true, (203781/500000)⟩, ⟨289, true, (464537/1000000)⟩, ⟨59, false, (606417/1000000)⟩, ⟨45, true, (481913/1000000)⟩, ⟨25, true, (92601/200000)⟩, ⟨256, true, (25119/100000)⟩, ⟨456, true, (295913/1000000)⟩, ⟨358, true, (519/3125)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 41, 42, 43, 44, 45, 46, 47, 51, 55, 56, 57, 58, 60, 61, 62, 65, 66, 69, 76, 77, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 110, [54, 7, 46, 90, 70], ⟨125, true, (175247/500000)⟩⟩, ⟨.polynomial 86, [30, 79, 54, 58, 66], ⟨345, true, (83029/500000)⟩⟩, ⟨.polynomial 9, [31, 78, 48, 52, 47], ⟨59, true, (237201/1000000)⟩⟩, ⟨.polynomial 129, [24, 79, 97, 50, 69], ⟨149, true, (23819/250000)⟩⟩, ⟨.polynomial 117, [21, 80, 98, 81, 70], ⟨189, true, (50771/500000)⟩⟩, ⟨.polynomial 87, [18, 47, 89, 1, 40], ⟨129, true, (29921/250000)⟩⟩, ⟨.polynomial 111, [102, 61, 101, 18, 65], ⟨26, true, (24007/200000)⟩⟩, ⟨.polynomial 133, [43, 42, 91, 63, 19], ⟨156, false, (132723/250000)⟩⟩]
def state96 : List Endpoint := [⟨156, false, (132723/250000)⟩, ⟨26, true, (24007/200000)⟩, ⟨129, true, (29921/250000)⟩, ⟨189, true, (50771/500000)⟩, ⟨149, true, (23819/250000)⟩, ⟨59, true, (237201/1000000)⟩, ⟨345, true, (83029/500000)⟩, ⟨125, true, (175247/500000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 12, [31, 86, 26, 90, 70], ⟨48, true, (30593/200000)⟩⟩, ⟨.polynomial 88, [91, 86, 15, 87, 71], ⟨148, true, (27663/250000)⟩⟩, ⟨.polynomial 130, [92, 58, 14, 88, 72], ⟨489, true, (94333/1000000)⟩⟩, ⟨.polynomial 124, [33, 87, 105, 61, 63], ⟨139, true, (66523/500000)⟩⟩, ⟨.polynomial 89, [96, 32, 54, 40, 6, 108, 79], ⟨269, true, (127471/1000000)⟩⟩, ⟨.polynomial 13, [13, 108, 97, 42, 47, 59, 87], ⟨136, true, (11159/62500)⟩⟩, ⟨.polynomial 90, [27, 109, 98, 67, 26, 60, 88], ⟨146, true, (329659/1000000)⟩⟩, ⟨.polynomial 91, [27, 12, 2, 68, 26, 110, 89], ⟨469, true, (148229/500000)⟩⟩]
def state97 : List Endpoint := [⟨469, true, (148229/500000)⟩, ⟨146, true, (329659/1000000)⟩, ⟨136, true, (11159/62500)⟩, ⟨269, true, (127471/1000000)⟩, ⟨139, true, (66523/500000)⟩, ⟨489, true, (94333/1000000)⟩, ⟨148, true, (27663/250000)⟩, ⟨48, true, (30593/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 92, [100, 35, 46, 62, 65, 111, 90], ⟨167, true, (153983/1000000)⟩⟩, ⟨.polynomial 93, [101, 35, 26, 63, 27, 112, 91], ⟨168, true, (301207/1000000)⟩⟩, ⟨.polynomial 94, [27, 15, 69, 113, 5, 36, 92], ⟨689, true, (276951/1000000)⟩⟩, ⟨.polynomial 19, [100, 34, 98, 37, 69, 110, 88], ⟨579, true, (223443/1000000)⟩⟩, ⟨.polynomial 24, [73, 104, 115, 33, 116, 19, 93], ⟨456, true, (74889/250000)⟩⟩, ⟨.polynomial 120, [74, 105, 68, 14, 67, 33, 88], ⟨256, true, (255151/1000000)⟩⟩, ⟨.polynomial 97, [63, 46, 113, 30, 13, 102, 83], ⟨47, true, (73031/500000)⟩⟩, ⟨.polynomial 125, [50, 55, 40, 112, 49, 103, 86], ⟨37, true, (4613/31250)⟩⟩]
def state98 : List Endpoint := [⟨37, true, (4613/31250)⟩, ⟨47, true, (73031/500000)⟩, ⟨256, true, (255151/1000000)⟩, ⟨456, true, (74889/250000)⟩, ⟨579, true, (223443/1000000)⟩, ⟨689, true, (276951/1000000)⟩, ⟨168, true, (301207/1000000)⟩, ⟨167, true, (153983/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 126, [77, 56, 102, 0, 15, 105, 89], ⟨347, true, (104289/1000000)⟩⟩, ⟨.polynomial 113, [39, 116, 78, 108, 79, 66, 100], ⟨578, true, (184607/1000000)⟩⟩, ⟨.polynomial 114, [39, 117, 47, 109, 53, 67, 101], ⟨178, true, (195053/1000000)⟩⟩, ⟨.polynomial 131, [38, 118, 47, 110, 52, 68, 102], ⟨789, true, (23003/125000)⟩⟩, ⟨.polynomial 33, [125, 8, 118, 44, 82, 107, 98], ⟨279, true, (192733/1000000)⟩⟩, ⟨.polynomial 134, [83, 102, 75], ⟨125, true, (177863/500000)⟩⟩, ⟨.polynomial 35, [23, 125, 8], ⟨25, true, (234093/500000)⟩⟩, ⟨.polynomial 100, [24, 33, 115], ⟨12, true, (82237/250000)⟩⟩]
def state99 : List Endpoint := [⟨12, true, (82237/250000)⟩, ⟨25, true, (234093/500000)⟩, ⟨125, true, (177863/500000)⟩, ⟨279, true, (192733/1000000)⟩, ⟨789, true, (23003/125000)⟩, ⟨178, true, (195053/1000000)⟩, ⟨578, true, (184607/1000000)⟩, ⟨347, true, (104289/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨12, true, (82237/250000)⟩, ⟨25, true, (234093/500000)⟩, ⟨125, true, (177863/500000)⟩, ⟨279, true, (192733/1000000)⟩, ⟨789, true, (23003/125000)⟩, ⟨178, true, (195053/1000000)⟩, ⟨578, true, (184607/1000000)⟩, ⟨347, true, (104289/1000000)⟩, ⟨37, true, (4613/31250)⟩, ⟨47, true, (73031/500000)⟩, ⟨256, true, (255151/1000000)⟩, ⟨456, true, (74889/250000)⟩, ⟨579, true, (223443/1000000)⟩, ⟨689, true, (276951/1000000)⟩, ⟨168, true, (301207/1000000)⟩, ⟨167, true, (153983/1000000)⟩, ⟨469, true, (148229/500000)⟩, ⟨146, true, (329659/1000000)⟩, ⟨136, true, (11159/62500)⟩, ⟨269, true, (127471/1000000)⟩, ⟨139, true, (66523/500000)⟩, ⟨489, true, (94333/1000000)⟩, ⟨148, true, (27663/250000)⟩, ⟨48, true, (30593/200000)⟩, ⟨156, false, (132723/250000)⟩, ⟨26, true, (24007/200000)⟩, ⟨189, true, (50771/500000)⟩, ⟨59, true, (237201/1000000)⟩, ⟨345, true, (83029/500000)⟩, ⟨69, true, (97439/1000000)⟩, ⟨16, true, (115913/1000000)⟩, ⟨36, true, (148053/1000000)⟩, ⟨368, true, (5352/15625)⟩, ⟨135, true, (233493/500000)⟩, ⟨268, true, (35347/100000)⟩, ⟨246, true, (15973/40000)⟩, ⟨245, true, (393453/1000000)⟩, ⟨58, true, (502479/1000000)⟩, ⟨57, true, (197269/500000)⟩, ⟨28, true, (362313/1000000)⟩, ⟨35, true, (352219/500000)⟩, ⟨267, true, (38551/250000)⟩, ⟨27, true, (176313/1000000)⟩, ⟨378, true, (65837/500000)⟩, ⟨57, false, (116437/200000)⟩, ⟨146, false, (265417/500000)⟩, ⟨157, true, (140493/500000)⟩, ⟨479, true, (11857/50000)⟩, ⟨147, true, (263451/1000000)⟩, ⟨179, true, (109909/1000000)⟩, ⟨468, true, (60741/500000)⟩, ⟨679, true, (93449/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 34, 35, 37, 39, 41, 44, 46, 50, 51, 58, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 75, 76, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 100, [66, 25, 77], ⟨16, false, (55093/250000)⟩⟩, ⟨.polynomial 101, [26, 30, 20], ⟨29, true, (68989/200000)⟩⟩, ⟨.polynomial 37, [10, 11, 9], ⟨34, true, (397967/1000000)⟩⟩, ⟨.polynomial 40, [92, 91, 14], ⟨45, true, (121389/250000)⟩⟩, ⟨.polynomial 41, [93, 34, 21], ⟨14, true, (134643/250000)⟩⟩, ⟨.polynomial 42, [94, 34, 21], ⟨49, true, (486897/1000000)⟩⟩, ⟨.polynomial 135, [94, 5, 30], ⟨15, false, (82283/125000)⟩⟩, ⟨.polynomial 102, [37, 93, 22], ⟨17, true, (22681/62500)⟩⟩]
def state100 : List Endpoint := [⟨17, true, (22681/62500)⟩, ⟨15, false, (82283/125000)⟩, ⟨49, true, (486897/1000000)⟩, ⟨14, true, (134643/250000)⟩, ⟨45, true, (121389/250000)⟩, ⟨34, true, (397967/1000000)⟩, ⟨29, true, (68989/200000)⟩, ⟨16, false, (55093/250000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 45, [94, 37, 59], ⟨79, true, (377337/1000000)⟩⟩, ⟨.polynomial 46, [94, 38, 22], ⟨89, true, (46739/100000)⟩⟩, ⟨.polynomial 49, [88, 86, 16], ⟨258, true, (370607/1000000)⟩⟩, ⟨.polynomial 50, [87, 14, 15], ⟨289, true, (469757/1000000)⟩⟩, ⟨.polynomial 122, [19, 85, 60], ⟨134, true, (23037/50000)⟩⟩, ⟨.polynomial 51, [20, 85, 60], ⟨349, true, (434429/1000000)⟩⟩, ⟨.polynomial 52, [88, 86, 26], ⟨359, true, (409443/1000000)⟩⟩, ⟨.polynomial 55, [7, 81], ⟨127, true, (4183/20000)⟩⟩]
def state101 : List Endpoint := [⟨127, true, (4183/20000)⟩, ⟨359, true, (409443/1000000)⟩, ⟨349, true, (434429/1000000)⟩, ⟨134, true, (23037/50000)⟩, ⟨289, true, (469757/1000000)⟩, ⟨258, true, (370607/1000000)⟩, ⟨89, true, (46739/100000)⟩, ⟨79, true, (377337/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 132, [12, 60], ⟨457, true, (52307/250000)⟩⟩, ⟨.polynomial 56, [2, 71], ⟨589, true, (133279/1000000)⟩⟩, ⟨.polynomial 115, [29, 63], ⟨145, true, (36029/250000)⟩⟩, ⟨.polynomial 57, [19], ⟨15, true, (82237/250000)⟩⟩, ⟨.polynomial 105, [48], ⟨135, false, (416971/500000)⟩⟩, ⟨.polynomial 105, [54], ⟨345, false, (266507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [88, 99, 52, 47, 62, 105, 55], ⟨356, true, (211177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [89, 100, 53, 48, 61, 101, 69], ⟨567, true, (209767/1000000)⟩⟩]
def state102 : List Endpoint := [⟨567, true, (209767/1000000)⟩, ⟨356, true, (211177/500000)⟩, ⟨345, false, (266507/500000)⟩, ⟨135, false, (416971/500000)⟩, ⟨15, true, (82237/250000)⟩, ⟨145, true, (36029/250000)⟩, ⟨589, true, (133279/1000000)⟩, ⟨457, true, (52307/250000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [90, 101, 54, 49, 61, 13, 94], ⟨568, true, (318003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [91, 102, 55, 50, 16, 28, 74], ⟨679, true, (47361/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [92, 103, 56, 51, 16, 14, 52], ⟨689, true, (278523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [92, 103, 111, 69, 116, 62, 77], ⟨467, true, (152577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [92, 47, 57, 53, 36, 110, 100], ⟨367, true, (21019/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [92, 6, 117, 60, 52, 104, 100], ⟨468, true, (24379/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 7, 118, 61, 117, 50, 99], ⟨169, true, (97249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [94, 105, 69, 39, 54, 106, 102], ⟨478, true, (49681/500000)⟩⟩]
def state103 : List Endpoint := [⟨478, true, (49681/500000)⟩, ⟨169, true, (97249/1000000)⟩, ⟨468, true, (24379/200000)⟩, ⟨367, true, (21019/200000)⟩, ⟨467, true, (152577/1000000)⟩, ⟨689, true, (278523/1000000)⟩, ⟨679, true, (47361/250000)⟩, ⟨568, true, (318003/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 106, 70, 40, 119, 52, 101], ⟨179, true, (4441/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [95, 76, 117, 41, 28, 20, 55], ⟨147, true, (133071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [96, 77, 118, 42, 28, 20, 55], ⟨479, true, (30007/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [97, 78, 119, 43, 15, 68, 105], ⟨157, true, (451/1600)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [97, 47, 124, 125, 33, 76], ⟨36, true, (29717/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [98, 48, 125, 126, 32, 17], ⟨16, true, (58463/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,5, true⟩, [99, 49, 126, 127, 105, 74], ⟨256, false, (45097/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [100, 50, 127, 128, 99, 20], ⟨146, false, (106117/200000)⟩⟩]
def state104 : List Endpoint := [⟨146, false, (106117/200000)⟩, ⟨256, false, (45097/100000)⟩, ⟨16, true, (58463/500000)⟩, ⟨36, true, (29717/200000)⟩, ⟨157, true, (451/1600)⟩, ⟨479, true, (30007/125000)⟩, ⟨147, true, (133071/500000)⟩, ⟨179, true, (4441/40000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨146, false, (106117/200000)⟩, ⟨256, false, (45097/100000)⟩, ⟨16, true, (58463/500000)⟩, ⟨36, true, (29717/200000)⟩, ⟨157, true, (451/1600)⟩, ⟨479, true, (30007/125000)⟩, ⟨147, true, (133071/500000)⟩, ⟨179, true, (4441/40000)⟩, ⟨478, true, (49681/500000)⟩, ⟨169, true, (97249/1000000)⟩, ⟨468, true, (24379/200000)⟩, ⟨367, true, (21019/200000)⟩, ⟨467, true, (152577/1000000)⟩, ⟨689, true, (278523/1000000)⟩, ⟨679, true, (47361/250000)⟩, ⟨568, true, (318003/1000000)⟩, ⟨567, true, (209767/1000000)⟩, ⟨345, false, (266507/500000)⟩, ⟨135, false, (416971/500000)⟩, ⟨15, true, (82237/250000)⟩, ⟨145, true, (36029/250000)⟩, ⟨589, true, (133279/1000000)⟩, ⟨457, true, (52307/250000)⟩, ⟨127, true, (4183/20000)⟩, ⟨359, true, (409443/1000000)⟩, ⟨289, true, (469757/1000000)⟩, ⟨79, true, (377337/1000000)⟩, ⟨15, false, (82283/125000)⟩, ⟨45, true, (121389/250000)⟩, ⟨34, true, (397967/1000000)⟩, ⟨29, true, (68989/200000)⟩, ⟨25, true, (234093/500000)⟩, ⟨125, true, (177863/500000)⟩, ⟨279, true, (192733/1000000)⟩, ⟨789, true, (23003/125000)⟩, ⟨178, true, (195053/1000000)⟩, ⟨347, true, (104289/1000000)⟩, ⟨47, true, (73031/500000)⟩, ⟨256, true, (255151/1000000)⟩, ⟨456, true, (74889/250000)⟩, ⟨168, true, (301207/1000000)⟩, ⟨469, true, (148229/500000)⟩, ⟨146, true, (329659/1000000)⟩, ⟨136, true, (11159/62500)⟩, ⟨269, true, (127471/1000000)⟩, ⟨26, true, (24007/200000)⟩, ⟨59, true, (237201/1000000)⟩, ⟨368, true, (5352/15625)⟩, ⟨268, true, (35347/100000)⟩, ⟨28, true, (362313/1000000)⟩, ⟨267, true, (38551/250000)⟩, ⟨57, false, (116437/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 33, 36, 37, 38, 41, 42, 43, 44, 45, 47, 49, 50, 51, 54, 56, 57, 58, 59, 65, 67, 72, 74, 79, 81, 84, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [60, 42, 2, 89, 84, 8, 35], ⟨678, true, (3331/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,9, true⟩, [52, 17, 87, 89, 47, 27], ⟨69, true, (12271/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [53, 18, 88, 90, 92, 85, 84], ⟨236, true, (15339/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [61, 9, 26, 83, 70, 64, 22], ⟨57, false, (116377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [56, 16, 54, 84, 85, 79, 51], ⟨378, true, (131871/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [59, 39, 77, 0, 95, 54, 35], ⟨27, true, (177449/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [60, 40, 78, 1, 3, 54, 50], ⟨267, true, (154723/1000000)⟩⟩, ⟨.polynomial 60, [93, 18], ⟨35, true, (140989/200000)⟩⟩]
def state105 : List Endpoint := [⟨35, true, (140989/200000)⟩, ⟨267, true, (154723/1000000)⟩, ⟨27, true, (177449/1000000)⟩, ⟨378, true, (131871/1000000)⟩, ⟨57, false, (116377/200000)⟩, ⟨236, true, (15339/125000)⟩, ⟨69, true, (12271/125000)⟩, ⟨678, true, (3331/31250)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 61, [2, 45, 88], ⟨24, true, (416511/1000000)⟩⟩, ⟨.polynomial 0, [54, 11, 86], ⟨12, true, (329961/1000000)⟩⟩, ⟨.polynomial 62, [4, 94, 86], ⟨28, true, (363449/1000000)⟩⟩, ⟨.polynomial 127, [56, 9, 55], ⟨29, true, (172837/500000)⟩⟩, ⟨.polynomial 64, [15, 14, 55], ⟨13, true, (88811/200000)⟩⟩, ⟨.polynomial 107, [102, 15, 55], ⟨14, true, (107917/200000)⟩⟩, ⟨.polynomial 67, [103, 12, 55], ⟨49, true, (243813/500000)⟩⟩, ⟨.polynomial 68, [103, 101, 31], ⟨57, true, (395767/1000000)⟩⟩]
def state106 : List Endpoint := [⟨57, true, (395767/1000000)⟩, ⟨49, true, (243813/500000)⟩, ⟨14, true, (107917/200000)⟩, ⟨13, true, (88811/200000)⟩, ⟨29, true, (172837/500000)⟩, ⟨28, true, (363449/1000000)⟩, ⟨12, true, (329961/1000000)⟩, ⟨24, true, (416511/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 69, [104, 101, 31], ⟨58, true, (504003/1000000)⟩⟩, ⟨.polynomial 116, [19, 102, 57], ⟨18, true, (511133/1000000)⟩⟩, ⟨.polynomial 70, [104, 16, 32], ⟨79, true, (95153/250000)⟩⟩, ⟨.polynomial 71, [104, 17, 32], ⟨89, true, (469691/1000000)⟩⟩, ⟨.polynomial 72, [100, 98, 42], ⟨245, true, (98807/250000)⟩⟩, ⟨.polynomial 108, [101, 44, 27], ⟨124, true, (142073/250000)⟩⟩, ⟨.polynomial 73, [102, 15, 34], ⟨246, true, (4003/10000)⟩⟩, ⟨.polynomial 74, [103, 56, 28], ⟨249, true, (525789/1000000)⟩⟩]
def state107 : List Endpoint := [⟨249, true, (525789/1000000)⟩, ⟨246, true, (4003/10000)⟩, ⟨124, true, (142073/250000)⟩, ⟨245, true, (98807/250000)⟩, ⟨89, true, (469691/1000000)⟩, ⟨79, true, (95153/250000)⟩, ⟨18, true, (511133/1000000)⟩, ⟨58, true, (504003/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 75, [47, 100, 59], ⟨128, true, (497203/1000000)⟩⟩, ⟨.polynomial 76, [18, 101, 24], ⟨268, true, (70863/200000)⟩⟩, ⟨.polynomial 119, [62, 99, 32], ⟨134, true, (463431/1000000)⟩⟩, ⟨.polynomial 78, [101, 100, 31], ⟨135, true, (3743/8000)⟩⟩, ⟨.polynomial 80, [101, 23, 63], ⟨138, true, (104981/250000)⟩⟩, ⟨.polynomial 81, [40, 24, 28], ⟨368, true, (171779/500000)⟩⟩, ⟨.polynomial 128, [25, 102, 64], ⟨389, true, (81779/200000)⟩⟩, ⟨.polynomial 4, [60, 119, 23, 120, 92], ⟨36, true, (148653/1000000)⟩⟩]
def state108 : List Endpoint := [⟨36, true, (148653/1000000)⟩, ⟨389, true, (81779/200000)⟩, ⟨368, true, (171779/500000)⟩, ⟨138, true, (104981/250000)⟩, ⟨135, true, (3743/8000)⟩, ⟨134, true, (463431/1000000)⟩, ⟨268, true, (70863/200000)⟩, ⟨128, true, (497203/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 109, [18, 120, 121, 51, 93], ⟨16, true, (117063/1000000)⟩⟩, ⟨.polynomial 123, [121, 14, 79, 119, 29], ⟨69, true, (49371/500000)⟩⟩, ⟨.polynomial 83, [124, 6, 21, 117, 97], ⟨123, true, (11937/62500)⟩⟩, ⟨.polynomial 136, [64, 106, 63, 110, 52], ⟨48, true, (38539/250000)⟩⟩, ⟨.polynomial 9, [28, 105, 55, 60, 54], ⟨59, true, (240119/1000000)⟩⟩, ⟨.polynomial 129, [23, 106, 124, 57, 64], ⟨149, true, (96593/1000000)⟩⟩, ⟨.polynomial 117, [20, 107, 125, 108, 65], ⟨189, true, (51253/500000)⟩⟩, ⟨.polynomial 87, [17, 48, 116, 1, 39], ⟨129, true, (12109/100000)⟩⟩]
def state109 : List Endpoint := [⟨129, true, (12109/100000)⟩, ⟨189, true, (51253/500000)⟩, ⟨149, true, (96593/1000000)⟩, ⟨59, true, (240119/1000000)⟩, ⟨48, true, (38539/250000)⟩, ⟨123, true, (11937/62500)⟩, ⟨69, true, (49371/500000)⟩, ⟨16, true, (117063/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨129, true, (12109/100000)⟩, ⟨189, true, (51253/500000)⟩, ⟨59, true, (240119/1000000)⟩, ⟨48, true, (38539/250000)⟩, ⟨123, true, (11937/62500)⟩, ⟨69, true, (49371/500000)⟩, ⟨16, true, (117063/1000000)⟩, ⟨36, true, (148653/1000000)⟩, ⟨389, true, (81779/200000)⟩, ⟨368, true, (171779/500000)⟩, ⟨138, true, (104981/250000)⟩, ⟨135, true, (3743/8000)⟩, ⟨134, true, (463431/1000000)⟩, ⟨268, true, (70863/200000)⟩, ⟨128, true, (497203/1000000)⟩, ⟨249, true, (525789/1000000)⟩, ⟨246, true, (4003/10000)⟩, ⟨124, true, (142073/250000)⟩, ⟨245, true, (98807/250000)⟩, ⟨89, true, (469691/1000000)⟩, ⟨79, true, (95153/250000)⟩, ⟨18, true, (511133/1000000)⟩, ⟨58, true, (504003/1000000)⟩, ⟨57, true, (395767/1000000)⟩, ⟨49, true, (243813/500000)⟩, ⟨14, true, (107917/200000)⟩, ⟨13, true, (88811/200000)⟩, ⟨29, true, (172837/500000)⟩, ⟨28, true, (363449/1000000)⟩, ⟨12, true, (329961/1000000)⟩, ⟨24, true, (416511/1000000)⟩, ⟨35, true, (140989/200000)⟩, ⟨267, true, (154723/1000000)⟩, ⟨27, true, (177449/1000000)⟩, ⟨378, true, (131871/1000000)⟩, ⟨57, false, (116377/200000)⟩, ⟨236, true, (15339/125000)⟩, ⟨146, false, (106117/200000)⟩, ⟨256, false, (45097/100000)⟩, ⟨157, true, (451/1600)⟩, ⟨479, true, (30007/125000)⟩, ⟨147, true, (133071/500000)⟩, ⟨179, true, (4441/40000)⟩, ⟨478, true, (49681/500000)⟩, ⟨169, true, (97249/1000000)⟩, ⟨468, true, (24379/200000)⟩, ⟨679, true, (47361/250000)⟩, ⟨15, true, (82237/250000)⟩, ⟨145, true, (36029/250000)⟩, ⟨589, true, (133279/1000000)⟩, ⟨127, true, (4183/20000)⟩, ⟨359, true, (409443/1000000)⟩, ⟨289, true, (469757/1000000)⟩, ⟨45, true, (121389/250000)⟩, ⟨25, true, (234093/500000)⟩, ⟨125, true, (177863/500000)⟩, ⟨256, true, (255151/1000000)⟩, ⟨456, true, (74889/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 54, 59, 60, 61, 63, 64, 65, 68, 71, 72, 78, 79, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.polynomial 111, [95, 56, 94, 16, 59], ⟨26, true, (60473/500000)⟩⟩, ⟨.polynomial 133, [39, 38, 84, 58, 17], ⟨156, false, (66019/125000)⟩⟩, ⟨.polynomial 88, [83, 78, 12, 79, 64], ⟨148, true, (55559/500000)⟩⟩, ⟨.polynomial 130, [84, 52, 11, 80, 65], ⟨489, true, (94973/1000000)⟩⟩, ⟨.polynomial 89, [87, 28, 48, 34, 4, 99, 70], ⟨269, true, (128973/1000000)⟩⟩, ⟨.polynomial 13, [9, 99, 88, 36, 41, 52, 78], ⟨136, true, (179257/1000000)⟩⟩, ⟨.polynomial 90, [23, 100, 89, 59, 22, 53, 79], ⟨146, true, (332877/1000000)⟩⟩, ⟨.polynomial 91, [23, 9, 2, 60, 22, 101, 80], ⟨469, true, (300929/1000000)⟩⟩]
def state110 : List Endpoint := [⟨469, true, (300929/1000000)⟩, ⟨146, true, (332877/1000000)⟩, ⟨136, true, (179257/1000000)⟩, ⟨269, true, (128973/1000000)⟩, ⟨489, true, (94973/1000000)⟩, ⟨148, true, (55559/500000)⟩, ⟨156, false, (66019/125000)⟩, ⟨26, true, (60473/500000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 92, [91, 31, 40, 55, 58, 102, 81], ⟨167, true, (77647/500000)⟩⟩, ⟨.polynomial 93, [92, 31, 22, 56, 23, 103, 82], ⟨168, true, (303859/1000000)⟩⟩, ⟨.polynomial 94, [23, 12, 62, 104, 5, 32, 83], ⟨689, true, (280823/1000000)⟩⟩, ⟨.polynomial 19, [91, 30, 89, 33, 62, 101, 79], ⟨579, true, (224973/1000000)⟩⟩, ⟨.polynomial 24, [65, 95, 106, 29, 107, 67, 84], ⟨456, true, (60493/200000)⟩⟩, ⟨.polynomial 120, [66, 96, 61, 12, 60, 29, 79], ⟨256, true, (257991/1000000)⟩⟩, ⟨.polynomial 97, [57, 40, 104, 26, 17, 93, 75], ⟨47, true, (29437/200000)⟩⟩, ⟨.polynomial 125, [44, 49, 36, 103, 43, 94, 78], ⟨37, true, (148747/1000000)⟩⟩]
def state111 : List Endpoint := [⟨37, true, (148747/1000000)⟩, ⟨47, true, (29437/200000)⟩, ⟨256, true, (257991/1000000)⟩, ⟨456, true, (60493/200000)⟩, ⟨579, true, (224973/1000000)⟩, ⟨689, true, (280823/1000000)⟩, ⟨168, true, (303859/1000000)⟩, ⟨167, true, (77647/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 126, [69, 50, 93, 0, 19, 96, 81], ⟨347, true, (13149/125000)⟩⟩, ⟨.polynomial 113, [35, 107, 70, 99, 71, 60, 91], ⟨578, true, (93067/500000)⟩⟩, ⟨.polynomial 114, [35, 108, 43, 100, 47, 61, 92], ⟨178, true, (196837/1000000)⟩⟩, ⟨.polynomial 131, [34, 109, 43, 101, 46, 62, 93], ⟨789, true, (2912/15625)⟩⟩, ⟨.polynomial 33, [116, 8, 109, 40, 74, 98, 89], ⟨279, true, (194701/1000000)⟩⟩, ⟨.polynomial 134, [75, 93, 68], ⟨125, true, (363727/1000000)⟩⟩, ⟨.polynomial 35, [21, 116, 8], ⟨25, true, (471937/1000000)⟩⟩, ⟨.polynomial 100, [22, 29, 106], ⟨12, true, (331009/1000000)⟩⟩]
def state112 : List Endpoint := [⟨12, true, (331009/1000000)⟩, ⟨25, true, (471937/1000000)⟩, ⟨125, true, (363727/1000000)⟩, ⟨279, true, (194701/1000000)⟩, ⟨789, true, (2912/15625)⟩, ⟨178, true, (196837/1000000)⟩, ⟨578, true, (93067/500000)⟩, ⟨347, true, (13149/125000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨12, true, (331009/1000000)⟩, ⟨25, true, (471937/1000000)⟩, ⟨125, true, (363727/1000000)⟩, ⟨279, true, (194701/1000000)⟩, ⟨789, true, (2912/15625)⟩, ⟨178, true, (196837/1000000)⟩, ⟨578, true, (93067/500000)⟩, ⟨347, true, (13149/125000)⟩, ⟨37, true, (148747/1000000)⟩, ⟨47, true, (29437/200000)⟩, ⟨256, true, (257991/1000000)⟩, ⟨456, true, (60493/200000)⟩, ⟨579, true, (224973/1000000)⟩, ⟨689, true, (280823/1000000)⟩, ⟨168, true, (303859/1000000)⟩, ⟨167, true, (77647/500000)⟩, ⟨469, true, (300929/1000000)⟩, ⟨146, true, (332877/1000000)⟩, ⟨136, true, (179257/1000000)⟩, ⟨269, true, (128973/1000000)⟩, ⟨489, true, (94973/1000000)⟩, ⟨148, true, (55559/500000)⟩, ⟨156, false, (66019/125000)⟩, ⟨26, true, (60473/500000)⟩, ⟨189, true, (51253/500000)⟩, ⟨59, true, (240119/1000000)⟩, ⟨48, true, (38539/250000)⟩, ⟨69, true, (49371/500000)⟩, ⟨16, true, (117063/1000000)⟩, ⟨36, true, (148653/1000000)⟩, ⟨368, true, (171779/500000)⟩, ⟨135, true, (3743/8000)⟩, ⟨268, true, (70863/200000)⟩, ⟨246, true, (4003/10000)⟩, ⟨58, true, (504003/1000000)⟩, ⟨57, true, (395767/1000000)⟩, ⟨28, true, (363449/1000000)⟩, ⟨35, true, (140989/200000)⟩, ⟨267, true, (154723/1000000)⟩, ⟨27, true, (177449/1000000)⟩, ⟨378, true, (131871/1000000)⟩, ⟨57, false, (116377/200000)⟩, ⟨146, false, (106117/200000)⟩, ⟨157, true, (451/1600)⟩, ⟨479, true, (30007/125000)⟩, ⟨147, true, (133071/500000)⟩, ⟨179, true, (4441/40000)⟩, ⟨468, true, (24379/200000)⟩, ⟨679, true, (47361/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 35, 37, 40, 46, 47, 52, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 69, 70, 82, 83, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 100, [60, 23, 71], ⟨16, false, (219461/1000000)⟩⟩, ⟨.polynomial 101, [24, 28, 20], ⟨29, true, (348661/1000000)⟩⟩, ⟨.polynomial 37, [10, 11, 9], ⟨34, true, (100281/250000)⟩⟩, ⟨.polynomial 40, [86, 85, 14], ⟨45, true, (97693/200000)⟩⟩, ⟨.polynomial 41, [87, 32, 21], ⟨14, true, (27147/50000)⟩⟩, ⟨.polynomial 42, [88, 32, 21], ⟨49, true, (492671/1000000)⟩⟩, ⟨.polynomial 135, [88, 5, 28], ⟨15, false, (654613/1000000)⟩⟩, ⟨.polynomial 102, [35, 87, 22], ⟨17, true, (365357/1000000)⟩⟩]
def state113 : List Endpoint := [⟨17, true, (365357/1000000)⟩, ⟨15, false, (654613/1000000)⟩, ⟨49, true, (492671/1000000)⟩, ⟨14, true, (27147/50000)⟩, ⟨45, true, (97693/200000)⟩, ⟨34, true, (100281/250000)⟩, ⟨29, true, (348661/1000000)⟩, ⟨16, false, (219461/1000000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 45, [88, 35, 56], ⟨79, true, (190593/500000)⟩⟩, ⟨.polynomial 46, [88, 36, 22], ⟨89, true, (94513/200000)⟩⟩, ⟨.polynomial 49, [82, 80, 16], ⟨258, true, (186067/500000)⟩⟩, ⟨.polynomial 50, [81, 14, 15], ⟨289, true, (474069/1000000)⟩⟩, ⟨.polynomial 122, [19, 79, 57], ⟨134, true, (232167/500000)⟩⟩, ⟨.polynomial 51, [20, 79, 57], ⟨349, true, (54781/125000)⟩⟩, ⟨.polynomial 52, [82, 80, 26], ⟨359, true, (410973/1000000)⟩⟩, ⟨.polynomial 55, [7, 75], ⟨127, true, (210569/1000000)⟩⟩]
def state114 : List Endpoint := [⟨127, true, (210569/1000000)⟩, ⟨359, true, (410973/1000000)⟩, ⟨349, true, (54781/125000)⟩, ⟨134, true, (232167/500000)⟩, ⟨289, true, (474069/1000000)⟩, ⟨258, true, (186067/500000)⟩, ⟨89, true, (94513/200000)⟩, ⟨79, true, (190593/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 132, [12, 57], ⟨457, true, (3291/15625)⟩⟩, ⟨.polynomial 115, [28, 59], ⟨145, true, (145589/1000000)⟩⟩, ⟨.polynomial 57, [18], ⟨15, true, (331009/1000000)⟩⟩, ⟨.polynomial 105, [50], ⟨345, false, (4257/8000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [80, 91, 48, 43, 57, 97, 51], ⟨356, true, (211553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [81, 92, 49, 44, 56, 93, 64], ⟨567, true, (105337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [82, 93, 50, 45, 56, 11, 86], ⟨568, true, (79789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [83, 94, 51, 46, 14, 26, 69], ⟨679, true, (47899/250000)⟩⟩]
def state115 : List Endpoint := [⟨679, true, (47899/250000)⟩, ⟨568, true, (79789/250000)⟩, ⟨567, true, (105337/500000)⟩, ⟨356, true, (211553/500000)⟩, ⟨345, false, (4257/8000)⟩, ⟨15, true, (331009/1000000)⟩, ⟨145, true, (145589/1000000)⟩, ⟨457, true, (3291/15625)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [84, 95, 52, 47, 14, 12, 48], ⟨689, true, (8821/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [84, 95, 103, 64, 108, 58, 72], ⟨467, true, (76463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [84, 45, 53, 49, 34, 102, 92], ⟨367, true, (105491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 6, 109, 56, 53, 96, 92], ⟨468, true, (122521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 96, 63, 36, 54, 97, 93], ⟨478, true, (3109/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [85, 69, 107, 37, 24, 16, 50], ⟨147, true, (67041/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [86, 70, 108, 38, 24, 16, 50], ⟨479, true, (60633/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [87, 71, 109, 39, 12, 62, 95], ⟨157, true, (56507/200000)⟩⟩]
def state116 : List Endpoint := [⟨157, true, (56507/200000)⟩, ⟨479, true, (60633/250000)⟩, ⟨147, true, (67041/250000)⟩, ⟨478, true, (3109/31250)⟩, ⟨468, true, (122521/1000000)⟩, ⟨367, true, (105491/1000000)⟩, ⟨467, true, (76463/500000)⟩, ⟨689, true, (8821/31250)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨157, true, (56507/200000)⟩, ⟨479, true, (60633/250000)⟩, ⟨147, true, (67041/250000)⟩, ⟨478, true, (3109/31250)⟩, ⟨468, true, (122521/1000000)⟩, ⟨367, true, (105491/1000000)⟩, ⟨467, true, (76463/500000)⟩, ⟨689, true, (8821/31250)⟩, ⟨679, true, (47899/250000)⟩, ⟨568, true, (79789/250000)⟩, ⟨567, true, (105337/500000)⟩, ⟨345, false, (4257/8000)⟩, ⟨15, true, (331009/1000000)⟩, ⟨145, true, (145589/1000000)⟩, ⟨457, true, (3291/15625)⟩, ⟨127, true, (210569/1000000)⟩, ⟨359, true, (410973/1000000)⟩, ⟨79, true, (190593/500000)⟩, ⟨15, false, (654613/1000000)⟩, ⟨14, true, (27147/50000)⟩, ⟨45, true, (97693/200000)⟩, ⟨34, true, (100281/250000)⟩, ⟨29, true, (348661/1000000)⟩, ⟨25, true, (471937/1000000)⟩, ⟨125, true, (363727/1000000)⟩, ⟨789, true, (2912/15625)⟩, ⟨178, true, (196837/1000000)⟩, ⟨256, true, (257991/1000000)⟩, ⟨456, true, (60493/200000)⟩, ⟨168, true, (303859/1000000)⟩, ⟨146, true, (332877/1000000)⟩, ⟨136, true, (179257/1000000)⟩, ⟨269, true, (128973/1000000)⟩, ⟨26, true, (60473/500000)⟩, ⟨59, true, (240119/1000000)⟩, ⟨368, true, (171779/500000)⟩, ⟨268, true, (70863/200000)⟩, ⟨28, true, (363449/1000000)⟩, ⟨35, true, (140989/200000)⟩, ⟨267, true, (154723/1000000)⟩, ⟨57, false, (116377/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨389, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 23, 25, 27, 28, 29, 30, 33, 34, 36, 37, 42, 43, 46, 49, 50, 51, 55, 57, 62, 64, 68, 69, 70, 73, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [47, 28, 72, 73, 21, 38], ⟨36, true, (74539/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [48, 29, 73, 74, 20, 13], ⟨16, true, (117793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [48, 32, 0, 75, 70, 5, 28], ⟨678, true, (106839/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,9, true⟩, [43, 13, 73, 75, 37, 20], ⟨69, true, (993/10000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [44, 14, 74, 76, 78, 71, 70], ⟨236, true, (122727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [50, 7, 20, 69, 57, 52, 17], ⟨57, false, (581667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [47, 12, 45, 70, 71, 65, 41], ⟨378, true, (132031/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,2, false⟩, [50, 32, 63, 0, 81, 44, 29], ⟨27, true, (44593/250000)⟩⟩]
def state117 : List Endpoint := [⟨27, true, (44593/250000)⟩, ⟨378, true, (132031/1000000)⟩, ⟨57, false, (581667/1000000)⟩, ⟨236, true, (122727/1000000)⟩, ⟨69, true, (993/10000)⟩, ⟨678, true, (106839/1000000)⟩, ⟨16, true, (117793/1000000)⟩, ⟨36, true, (74539/500000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,6, true⟩, [51, 33, 64, 1, 3, 44, 40], ⟨267, true, (2424/15625)⟩⟩, ⟨.polynomial 60, [79, 14], ⟨35, true, (705341/1000000)⟩⟩, ⟨.polynomial 0, [43, 8, 71], ⟨12, true, (331739/1000000)⟩⟩, ⟨.polynomial 62, [3, 79, 71], ⟨28, true, (91093/250000)⟩⟩, ⟨.polynomial 64, [11, 10, 43], ⟨13, true, (27883/62500)⟩⟩, ⟨.polynomial 107, [86, 11, 43], ⟨14, true, (54367/100000)⟩⟩, ⟨.polynomial 68, [86, 84, 24], ⟨57, true, (198337/500000)⟩⟩, ⟨.polynomial 69, [87, 84, 24], ⟨58, true, (126289/250000)⟩⟩]
def state118 : List Endpoint := [⟨58, true, (126289/250000)⟩, ⟨57, true, (198337/500000)⟩, ⟨14, true, (54367/100000)⟩, ⟨13, true, (27883/62500)⟩, ⟨28, true, (91093/250000)⟩, ⟨12, true, (331739/1000000)⟩, ⟨35, true, (705341/1000000)⟩, ⟨267, true, (2424/15625)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 116, [14, 85, 45], ⟨18, true, (128663/250000)⟩⟩, ⟨.polynomial 70, [87, 13, 25], ⟨79, true, (47987/125000)⟩⟩, ⟨.polynomial 71, [87, 14, 25], ⟨89, true, (118643/250000)⟩⟩, ⟨.polynomial 72, [83, 81, 33], ⟨245, true, (24789/62500)⟩⟩, ⟨.polynomial 108, [84, 35, 22], ⟨124, true, (571733/1000000)⟩⟩, ⟨.polynomial 73, [85, 12, 27], ⟨246, true, (200531/500000)⟩⟩, ⟨.polynomial 78, [80, 79, 22], ⟨135, true, (93707/200000)⟩⟩, ⟨.polynomial 81, [28, 16, 20], ⟨368, true, (344361/1000000)⟩⟩]
def state119 : List Endpoint := [⟨368, true, (344361/1000000)⟩, ⟨135, true, (93707/200000)⟩, ⟨246, true, (200531/500000)⟩, ⟨124, true, (571733/1000000)⟩, ⟨245, true, (24789/62500)⟩, ⟨89, true, (118643/250000)⟩, ⟨79, true, (47987/125000)⟩, ⟨18, true, (128663/250000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨368, true, (344361/1000000)⟩, ⟨135, true, (93707/200000)⟩, ⟨246, true, (200531/500000)⟩, ⟨124, true, (571733/1000000)⟩, ⟨245, true, (24789/62500)⟩, ⟨89, true, (118643/250000)⟩, ⟨79, true, (47987/125000)⟩, ⟨18, true, (128663/250000)⟩, ⟨58, true, (126289/250000)⟩, ⟨57, true, (198337/500000)⟩, ⟨14, true, (54367/100000)⟩, ⟨13, true, (27883/62500)⟩, ⟨28, true, (91093/250000)⟩, ⟨12, true, (331739/1000000)⟩, ⟨35, true, (705341/1000000)⟩, ⟨267, true, (2424/15625)⟩, ⟨27, true, (44593/250000)⟩, ⟨378, true, (132031/1000000)⟩, ⟨57, false, (581667/1000000)⟩, ⟨236, true, (122727/1000000)⟩, ⟨157, true, (56507/200000)⟩, ⟨479, true, (60633/250000)⟩, ⟨478, true, (3109/31250)⟩, ⟨468, true, (122521/1000000)⟩, ⟨345, false, (4257/8000)⟩, ⟨15, true, (331009/1000000)⟩, ⟨145, true, (145589/1000000)⟩, ⟨127, true, (210569/1000000)⟩, ⟨359, true, (410973/1000000)⟩, ⟨15, false, (654613/1000000)⟩, ⟨45, true, (97693/200000)⟩, ⟨34, true, (100281/250000)⟩, ⟨25, true, (471937/1000000)⟩, ⟨125, true, (363727/1000000)⟩, ⟨256, true, (257991/1000000)⟩, ⟨59, true, (240119/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 27, 28, 35, 36, 37, 39, 40, 42, 44, 45, 47, 48, 51, 58, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.polynomial 109, [10, 64, 65, 25, 40], ⟨16, true, (117891/1000000)⟩⟩, ⟨.polynomial 83, [67, 2, 12, 61, 43], ⟨123, true, (95861/500000)⟩⟩, ⟨.polynomial 136, [33, 50, 32, 54, 26], ⟨48, true, (77737/500000)⟩⟩, ⟨.polynomial 137, [35, 31, 38, 63, 45], ⟨259, true, (74429/250000)⟩⟩, ⟨.polynomial 129, [14, 51, 67, 30, 33], ⟨149, true, (48961/500000)⟩⟩, ⟨.polynomial 111, [70, 39, 69, 7, 42], ⟨26, true, (12161/100000)⟩⟩, ⟨.polynomial 13, [4, 70, 60, 20, 25, 31, 51], ⟨136, true, (179783/1000000)⟩⟩, ⟨.polynomial 90, [10, 71, 61, 37, 9, 32, 52], ⟨146, true, (167647/500000)⟩⟩]
def state120 : List Endpoint := [⟨146, true, (167647/500000)⟩, ⟨136, true, (179783/1000000)⟩, ⟨26, true, (12161/100000)⟩, ⟨149, true, (48961/500000)⟩, ⟨259, true, (74429/250000)⟩, ⟨48, true, (77737/500000)⟩, ⟨123, true, (95861/500000)⟩, ⟨16, true, (117891/1000000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 92, [62, 17, 23, 33, 35, 72, 53], ⟨167, true, (39067/250000)⟩⟩, ⟨.polynomial 19, [60, 14, 58, 17, 37, 70, 50], ⟨579, true, (226203/1000000)⟩⟩, ⟨.polynomial 24, [40, 64, 74, 13, 75, 43, 54], ⟨456, true, (38193/125000)⟩⟩, ⟨.polynomial 125, [24, 28, 18, 70, 23, 61, 49], ⟨37, true, (74791/500000)⟩⟩, ⟨.polynomial 113, [16, 73, 42, 65, 44, 34, 58], ⟨578, true, (187341/1000000)⟩⟩, ⟨.polynomial 114, [16, 74, 23, 66, 26, 35, 59], ⟨178, true, (24771/125000)⟩⟩, ⟨.polynomial 33, [80, 4, 74, 20, 46, 63, 56], ⟨279, true, (7851/40000)⟩⟩, ⟨.polynomial 100, [9, 14, 69], ⟨12, true, (332501/1000000)⟩⟩]
def state121 : List Endpoint := [⟨12, true, (332501/1000000)⟩, ⟨279, true, (7851/40000)⟩, ⟨178, true, (24771/125000)⟩, ⟨578, true, (187341/1000000)⟩, ⟨37, true, (74791/500000)⟩, ⟨456, true, (38193/125000)⟩, ⟨579, true, (226203/1000000)⟩, ⟨167, true, (39067/250000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 39, [4, 77, 33], ⟨38, true, (374613/1000000)⟩⟩, ⟨.polynomial 41, [82, 16, 9], ⟨14, true, (109237/200000)⟩⟩, ⟨.polynomial 102, [17, 80, 9], ⟨17, true, (367159/1000000)⟩⟩, ⟨.polynomial 48, [76, 4, 40], ⟨249, true, (531807/1000000)⟩⟩, ⟨.polynomial 49, [75, 73, 7], ⟨258, true, (373341/1000000)⟩⟩, ⟨.polynomial 52, [72, 70, 11], ⟨359, true, (412203/1000000)⟩⟩, ⟨.polynomial 57, [6], ⟨15, true, (332501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [67, 77, 22, 17, 32, 78, 43], ⟨567, true, (13209/62500)⟩⟩]
def state122 : List Endpoint := [⟨567, true, (13209/62500)⟩, ⟨15, true, (332501/1000000)⟩, ⟨359, true, (412203/1000000)⟩, ⟨258, true, (373341/1000000)⟩, ⟨249, true, (531807/1000000)⟩, ⟨17, true, (367159/1000000)⟩, ⟨14, true, (109237/200000)⟩, ⟨38, true, (374613/1000000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def kept123 : List Endpoint := [⟨567, true, (13209/62500)⟩, ⟨15, true, (332501/1000000)⟩, ⟨359, true, (412203/1000000)⟩, ⟨258, true, (373341/1000000)⟩, ⟨249, true, (531807/1000000)⟩, ⟨17, true, (367159/1000000)⟩, ⟨14, true, (109237/200000)⟩, ⟨38, true, (374613/1000000)⟩, ⟨12, true, (332501/1000000)⟩, ⟨178, true, (24771/125000)⟩, ⟨37, true, (74791/500000)⟩, ⟨456, true, (38193/125000)⟩, ⟨146, true, (167647/500000)⟩, ⟨136, true, (179783/1000000)⟩, ⟨149, true, (48961/500000)⟩, ⟨259, true, (74429/250000)⟩, ⟨48, true, (77737/500000)⟩, ⟨368, true, (344361/1000000)⟩, ⟨246, true, (200531/500000)⟩, ⟨245, true, (24789/62500)⟩, ⟨58, true, (126289/250000)⟩, ⟨57, true, (198337/500000)⟩, ⟨35, true, (705341/1000000)⟩, ⟨267, true, (2424/15625)⟩, ⟨27, true, (44593/250000)⟩, ⟨57, false, (581667/1000000)⟩, ⟨468, true, (122521/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked123 : references state122 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 16, 17, 19, 20, 21, 24, 26, 28, 32, 33, 38, 39, 40, 42, 47, 60, 63, 64, 66, 67, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90] = some kept123 := by decide +kernel

def steps123 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [31, 37, 44, 24, 47, 18, 26], ⟨467, true, (153297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [31, 36, 22, 11, 17, 37, 34], ⟨478, true, (24907/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [31, 13, 48, 49, 8, 3], ⟨16, true, (118431/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [31, 15, 0, 50, 47, 1, 12], ⟨678, true, (107031/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [29, 4, 49, 50, 52, 47, 46], ⟨236, true, (61369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [32, 4, 28, 45, 46, 41, 22], ⟨378, true, (33039/250000)⟩⟩]
def state123 : List Endpoint := [⟨378, true, (33039/250000)⟩, ⟨236, true, (61369/500000)⟩, ⟨678, true, (107031/1000000)⟩, ⟨16, true, (118431/1000000)⟩, ⟨478, true, (24907/250000)⟩, ⟨467, true, (153297/1000000)⟩] ++ kept123
theorem checked123 : replayWithCorners facts clauses kept123 steps123 = some state123 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-332501/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-374613/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-705341/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-77737/500000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-126289/250000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-332501/1000000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-373341/1000000),[])]
def factor9 : Polynomial := [((37711/62500),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor10 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-531807/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-74429/250000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-412203/1000000),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-48961/500000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-61369/500000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-344361/1000000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((86807/125000),[]), (1,[3, 6])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-118431/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-179783/1000000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-33039/250000),[])]
def factor23 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-367159/1000000),[])]
def factor24 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-24771/125000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-107031/1000000),[])]
def factor26 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
def factor31 : Polynomial := [(1,[4]),(-1,[1])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state123, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (332501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((332501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (374613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((374613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (705341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((705341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (77737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((77737/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (126289/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((126289/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (332501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((332501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (373341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((373341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (24789/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((24789/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (531807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((531807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (74429/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((74429/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (412203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((412203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (48961/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((48961/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (61369/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((61369/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (344361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((344361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (38193/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((38193/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (118431/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((118431/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (179783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((179783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (33039/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((33039/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (367159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((367159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (24771/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((24771/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (107031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((107031/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((257477/1000000),(36563/125000)), ((449473/1000000),(19709/40000)), ((767417/1000000),(798949/1000000)), ((15703/20000),(42393/50000)), ((278183/500000),(367391/500000)), ((718119/1000000),(42393/50000)), ((81749/500000),(120073/500000)), ((166269/500000),(111361/250000)), ((111921/200000),(678029/1000000)), ((3937/15625),(24529/62500)), ((94951/100000),1), ((385293/1000000),(448003/1000000)), ((39381/250000),(150961/500000)), ((438989/500000),1)]

def box0 : Box := [((31/251),(4669/15625)), ((17663/40000),(31657/55000)), ((316201/500000),(220/251)), ((540767/1000000),(220/251)), ((17663/40000),(220/251)), ((10956/15625),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((7031/10000),1), ((385293/1000000),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(4669/15625)⟩, ⟨0,1,true,(17663/40000)⟩, ⟨0,5,true,(10956/15625)⟩, ⟨1,11,true,(385293/1000000)⟩, ⟨2,2,true,(316201/500000)⟩, ⟨3,3,true,(540767/1000000)⟩, ⟨4,10,true,(7031/10000)⟩, ⟨5,4,true,(17663/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(4669/15625)), ((17663/40000),(31657/55000)), ((28823/40000),(810669/1000000)), ((68979/125000),(220/251)), ((17663/40000),(367391/500000)), ((10956/15625),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((203729/250000),1), ((385293/1000000),(31657/55000)), ((31/251),(218533/500000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(28823/40000)⟩, ⟨7,3,true,(68979/125000)⟩, ⟨7,10,true,(396577/500000)⟩, ⟨8,10,true,(203729/250000)⟩, ⟨9,4,false,(367391/500000)⟩, ⟨10,12,false,(489811/1000000)⟩, ⟨11,12,false,(218533/500000)⟩, ⟨12,2,false,(810669/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(4669/15625)), ((17663/40000),(31657/55000)), ((28823/40000),(810669/1000000)), ((718119/1000000),(220/251)), ((17663/40000),(367391/500000)), ((10956/15625),(42393/50000)), ((31/251),(100093/200000)), ((166269/500000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((94951/100000),1), ((385293/1000000),(135917/250000)), ((31/251),(34519/100000)), ((438989/500000),1)]
def cutGroup2 : List Cut := [⟨12,3,true,(718119/1000000)⟩, ⟨12,10,true,(94951/100000)⟩, ⟨12,11,false,(135917/250000)⟩, ⟨13,12,false,(34519/100000)⟩, ⟨14,13,true,(801197/1000000)⟩, ⟨15,5,false,(42393/50000)⟩, ⟨15,13,true,(438989/500000)⟩, ⟨16,7,true,(166269/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(4669/15625)), ((17663/40000),(31657/55000)), ((28823/40000),(810669/1000000)), ((718119/1000000),(220/251)), ((17663/40000),(367391/500000)), ((10956/15625),(42393/50000)), ((81749/500000),(11227/40000)), ((166269/500000),(455091/1000000)), ((506877/1000000),(390199/500000)), ((3937/15625),(111089/200000)), ((94951/100000),1), ((385293/1000000),(135917/250000)), ((31/251),(34519/100000)), ((438989/500000),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(419647/1000000)⟩, ⟨18,7,false,(306701/500000)⟩, ⟨19,6,true,(81749/500000)⟩, ⟨20,6,false,(11227/40000)⟩, ⟨20,7,false,(455091/1000000)⟩, ⟨21,9,true,(3937/15625)⟩, ⟨22,8,false,(390199/500000)⟩, ⟨23,8,true,(506877/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36563/125000)), ((449473/1000000),(31657/55000)), ((28823/40000),(810669/1000000)), ((718119/1000000),(220/251)), ((17663/40000),(367391/500000)), ((10956/15625),(42393/50000)), ((81749/500000),(120073/500000)), ((166269/500000),(111361/250000)), ((111921/200000),(678029/1000000)), ((3937/15625),(24529/62500)), ((94951/100000),1), ((385293/1000000),(135917/250000)), ((31/251),(34519/100000)), ((438989/500000),1)]
def cutGroup4 : List Cut := [⟨24,9,false,(99101/200000)⟩, ⟨25,9,false,(24529/62500)⟩, ⟨26,0,false,(36563/125000)⟩, ⟨27,8,false,(678029/1000000)⟩, ⟨28,1,true,(449473/1000000)⟩, ⟨28,6,false,(120073/500000)⟩, ⟨28,7,false,(111361/250000)⟩, ⟨29,8,true,(111921/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((257477/1000000),(36563/125000)), ((449473/1000000),(19709/40000)), ((767417/1000000),(798949/1000000)), ((15703/20000),(42393/50000)), ((449473/1000000),(367391/500000)), ((718119/1000000),(42393/50000)), ((81749/500000),(120073/500000)), ((166269/500000),(111361/250000)), ((111921/200000),(678029/1000000)), ((3937/15625),(24529/62500)), ((94951/100000),1), ((385293/1000000),(135917/250000)), ((31/251),(34519/100000)), ((438989/500000),1)]
def cutGroup5 : List Cut := [⟨30,3,false,(42393/50000)⟩, ⟨30,5,true,(718119/1000000)⟩, ⟨31,4,true,(449473/1000000)⟩, ⟨32,0,true,(257477/1000000)⟩, ⟨32,1,false,(19709/40000)⟩, ⟨32,2,true,(767417/1000000)⟩, ⟨33,2,false,(798949/1000000)⟩, ⟨33,3,true,(15703/20000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨33,11,false,(448003/1000000)⟩, ⟨34,4,true,(278183/500000)⟩, ⟨34,12,false,(150961/500000)⟩, ⟨35,12,true,(39381/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state123, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state123, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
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
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hkept123 := retain_endpoints hstate122 retainChecked123
  have hstate123 := replayWithCorners_sound hs hx hr hkept123 checked123
  exact coordinate_false p hbox hs hstate123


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpppp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppppppp
