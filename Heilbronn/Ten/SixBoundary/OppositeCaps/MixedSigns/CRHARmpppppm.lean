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

/-! The scalar contradiction of the HA/CR route Rmpppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmpppppm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb23 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,1) false) :: (Bracket.fact (7,8,2) false) :: tb15
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  exact ht23

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13159530989/15750250000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨156, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (118085579001/250000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (-1,[35, 237]), (1,[37, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,4,5,7⟩
def clause : Clause := [[(1,[48, 578]), (-1,[58, 478]), (-1,[78, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [[(-1,[235, 78]), (-1,[357, 28]), (1,[257, 38]), (-1,[237, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 3 1 7
def clause : Clause := [[(-1,[123, 78]), (-1,[137, 28]), (1,[127, 38]), (-1,[237, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 1 7
def clause : Clause := [[(-1,[124, 78]), (1,[147, 28]), (-1,[127, 48]), (-1,[247, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (-1,[57, 234]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 3 6 9
def clause : Clause := [[(-1,[36, 129]), (1,[369, 12]), (-1,[69, 123]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (1,[456, 12]), (-1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 5 6 7
def clause : Clause := [[(-1,[56, 127]), (1,[567, 12]), (-1,[67, 125]), (-1,[57, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (1,[568, 12]), (-1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [[(1,[12, 356]), (-1,[126, 35]), (-1,[16, 235]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(1,[27, 358]), (-1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(1,[47, 358]), (-1,[478, 35]), (-1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(1,[267, 358]), (-1,[678, 235]), (-1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(1,[467, 358]), (-1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 5 0 2 7 8
def clause : Clause := [[(-1,[27, 458]), (-1,[278, 45]), (-1,[78, 245]), (1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 9 0 2 7 8
def clause : Clause := [[(-1,[27, 489]), (-1,[278, 49]), (-1,[78, 249]), (1,[28, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (1,[38, 279]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,2,7,9⟩
def clause : Clause := [[(-1,[23, 379]), (1,[37, 239]), (-1,[39, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,5,7,8⟩
def clause : Clause := [[(-1,[35, 378]), (1,[37, 358]), (-1,[38, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,5,6,7,8⟩
def clause : Clause := [[(-1,[356, 378]), (-1,[357, 368]), (1,[358, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(1,[47, 578]), (-1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,4,5,6,7⟩
def clause : Clause := [[(-1,[458, 678]), (1,[468, 578]), (-1,[478, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (1,[168, 25]), (-1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [[(-1,[234, 78]), (1,[347, 28]), (-1,[247, 38]), (-1,[237, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(-1,[237, 89]), (-1,[379, 28]), (1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (1,[578, 24]), (-1,[78, 245]), (-1,[58, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 6 0 5 1 8
def clause : Clause := [[(-1,[15, 268]), (-1,[158, 26]), (1,[18, 256]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 7 3 4 5 8
def clause : Clause := [[(1,[345, 278]), (-1,[458, 237]), (-1,[358, 247]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(1,[147, 358]), (-1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 7 0 2 3 8
def clause : Clause := [[(-1,[23, 478]), (-1,[238, 47]), (-1,[38, 247]), (1,[28, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 5 7 3 1 6 8
def clause : Clause := [[(-1,[136, 578]), (-1,[168, 357]), (-1,[368, 157]), (1,[138, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(-1,[15]), (1,[19]), (1,[59]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(1,[57]), (-1,[78]), (-1,[58]), (1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (-1,[378]), (1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C125

namespace C126
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C126

namespace C127
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(1,[235, 137]), (-1,[123, 357]), (-1,[237, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [[(-1,[136, 189]), (-1,[138, 169]), (1,[139, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 5 2 6 8 9
def clause : Clause := [[(-1,[268, 59]), (1,[689, 25]), (-1,[289, 56]), (-1,[269, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (-1,[479, 235]), (1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 1 6 0 2 3 8
def clause : Clause := [[(-1,[23, 168]), (-1,[238, 16]), (-1,[38, 126]), (1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 7 8 0 2 4 5
def clause : Clause := [[(1,[24, 578]), (-1,[245, 78]), (-1,[45, 278]), (-1,[25, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(1,[24, 789]), (-1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (1,[57]), (1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(1,[157]), (1,[578]), (-1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C151

namespace C152
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨3,5,7,8,9⟩
def clause : Clause := [[(-1,[357, 389]), (1,[358, 379]), (-1,[359, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(1,[45, 579]), (-1,[57, 459]), (-1,[59, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨5,0,1,7,9⟩
def clause : Clause := [[(-1,[15, 579]), (-1,[57, 159]), (1,[59, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨1,0,2,5,8⟩
def clause : Clause := [[(-1,[12, 158]), (-1,[15, 128]), (1,[18, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 0 5 2 4 6 9
def clause : Clause := [[(-1,[246, 59]), (1,[469, 25]), (-1,[269, 45]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(1,[124, 367]), (-1,[146, 237]), (-1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(1,[145, 379]), (-1,[159, 347]), (-1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(1,[124, 369]), (-1,[146, 239]), (-1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨8,0,3,1,7⟩
def clause : Clause := [[(1,[38, 178]), (-1,[18, 378]), (-1,[78, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨8,4,5,1,7⟩
def clause : Clause := [[(-1,[458, 178]), (1,[148, 578]), (-1,[478, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(-1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 3 5 0 2 4 1
def clause : Clause := [[(-1,[24, 135]), (1,[124, 35]), (-1,[14, 235]), (-1,[12, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 3 5 2 4 7 8
def clause : Clause := [[(-1,[247, 358]), (-1,[478, 235]), (1,[278, 345]), (-1,[248, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 6 8 2 4 5 1
def clause : Clause := [[(-1,[245, 168]), (-1,[145, 268]), (-1,[125, 468]), (1,[124, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(-1,[15]), (1,[16]), (-1,[56]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [[(1,[25, 16]), (-1,[12, 56]), (-1,[26, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [[(-1,[34, 16]), (-1,[13, 46]), (1,[36, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(1,[14, 67]), (-1,[46, 17]), (-1,[47, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨0,5,1,6,7⟩
def clause : Clause := [[(-1,[15, 67]), (-1,[56, 17]), (1,[57, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨2,0,3,5,7⟩
def clause : Clause := [[(-1,[23, 257]), (-1,[25, 237]), (1,[27, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.plucker ⟨5,3,1,8,9⟩
def clause : Clause := [[(-1,[135, 589]), (-1,[358, 159]), (1,[359, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(1,[14, 157]), (-1,[15, 147]), (-1,[17, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.plucker ⟨1,0,4,5,8⟩
def clause : Clause := [[(1,[14, 158]), (-1,[15, 148]), (-1,[18, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(1,[37, 178]), (-1,[17, 378]), (-1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(1,[48, 178]), (-1,[18, 478]), (-1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.plucker ⟨8,3,5,1,9⟩
def clause : Clause := [[(-1,[358, 189]), (-1,[138, 589]), (1,[389, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 0 3 2 4 5 1
def clause : Clause := [[(-1,[245, 13]), (-1,[145, 23]), (-1,[125, 34]), (1,[124, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [[(1,[135, 49]), (-1,[159, 34]), (-1,[139, 45]), (-1,[359, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 0 4 5 1 8 9
def clause : Clause := [[(1,[158, 49]), (-1,[189, 45]), (-1,[589, 14]), (-1,[159, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 0 8 2 4 5 1
def clause : Clause := [[(-1,[245, 18]), (-1,[145, 28]), (-1,[125, 48]), (1,[124, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 2 5 0 4 1 9
def clause : Clause := [[(-1,[14, 259]), (-1,[149, 25]), (-1,[19, 245]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (1,[57, 124]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 2 1 3 4 5 7
def clause : Clause := [[(1,[345, 127]), (-1,[457, 123]), (-1,[357, 124]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C216

namespace C217
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C217

namespace C218
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C218

namespace C219
def rel : Relation := Relation.six 3 4 0 5 7 8
def clause : Clause := [[(-1,[57, 348]), (1,[578, 34]), (-1,[78, 345]), (-1,[58, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C219

namespace C220
def rel : Relation := Relation.six 3 4 0 5 8 9
def clause : Clause := [[(1,[58, 349]), (-1,[589, 34]), (-1,[89, 345]), (-1,[59, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C220

namespace C221
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C221

namespace C222
def rel : Relation := Relation.six 3 7 0 2 4 5
def clause : Clause := [[(-1,[24, 357]), (1,[245, 37]), (-1,[45, 237]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C222

namespace C223
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C223

namespace C224
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C224

namespace C225
def rel : Relation := Relation.six 3 9 0 2 4 1
def clause : Clause := [[(-1,[24, 139]), (1,[124, 39]), (-1,[14, 239]), (-1,[12, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C225

namespace C226
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C226

namespace C227
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C227

namespace C228
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C228

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause, C217.clause, C218.clause, C219.clause, C220.clause, C221.clause, C222.clause, C223.clause, C224.clause, C225.clause, C226.clause, C227.clause, C228.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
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
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    signed_clause hs C125.terms (by
      have h := p.upper_area.1
      norm_num [C125.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C126.terms (by
      have h := p.upper_area.2
      norm_num [C126.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel true (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel false (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel true (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel false (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel false (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel true (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel false (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel true (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel false (by decide) (by decide +kernel)),
    (by rw [← C217.index_eq]; exact equation_clause hs C217.rel false (by decide) (by decide +kernel)),
    (by rw [← C218.index_eq]; exact equation_clause hs C218.rel true (by decide) (by decide +kernel)),
    (by rw [← C219.index_eq]; exact equation_clause hs C219.rel false (by decide) (by decide +kernel)),
    (by rw [← C220.index_eq]; exact equation_clause hs C220.rel false (by decide) (by decide +kernel)),
    (by rw [← C221.index_eq]; exact equation_clause hs C221.rel false (by decide) (by decide +kernel)),
    (by rw [← C222.index_eq]; exact equation_clause hs C222.rel false (by decide) (by decide +kernel)),
    (by rw [← C223.index_eq]; exact equation_clause hs C223.rel true (by decide) (by decide +kernel)),
    (by rw [← C224.index_eq]; exact equation_clause hs C224.rel false (by decide) (by decide +kernel)),
    (by rw [← C225.index_eq]; exact equation_clause hs C225.rel false (by decide) (by decide +kernel)),
    (by rw [← C226.index_eq]; exact equation_clause hs C226.rel true (by decide) (by decide +kernel)),
    (by rw [← C227.index_eq]; exact equation_clause hs C227.rel false (by decide) (by decide +kernel)),
    (by rw [← C228.index_eq]; exact equation_clause hs C228.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 73, 50], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [15, 67, 39], ⟨37, false, (77153/200000)⟩⟩, ⟨.polynomial 2, [6, 41, 40], ⟨578, false, (344911/1000000)⟩⟩, ⟨.polynomial 3, [86, 79, 85, 81, 16], ⟨36, true, (3181/31250)⟩⟩, ⟨.polynomial 4, [92, 61, 90, 67, 26], ⟨123, true, (100829/1000000)⟩⟩, ⟨.polynomial 5, [93, 44, 87, 66, 3], ⟨235, true, (34073/250000)⟩⟩, ⟨.polynomial 6, [49, 45, 48, 46, 11], ⟨137, true, (72309/500000)⟩⟩, ⟨.polynomial 7, [88, 33, 77, 47, 9], ⟨15, true, (1207/12500)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (1207/12500)⟩, ⟨137, true, (72309/500000)⟩, ⟨235, true, (34073/250000)⟩, ⟨123, true, (100829/1000000)⟩, ⟨36, true, (3181/31250)⟩, ⟨578, false, (344911/1000000)⟩, ⟨37, false, (77153/200000)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [89, 34, 78, 48, 18], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 8, [82, 56, 77, 59, 8], ⟨168, true, (69917/500000)⟩⟩, ⟨.polynomial 9, [78, 56, 77, 57, 9], ⟨689, true, (69917/500000)⟩⟩, ⟨.polynomial 10, [85, 41, 77, 46, 8], ⟨48, true, (6269/62500)⟩⟩, ⟨.polynomial 11, [6, 78, 51, 96, 73, 86, 26], ⟨257, true, (112929/1000000)⟩⟩, ⟨.polynomial 12, [8, 79, 6, 97, 74, 84, 27], ⟨127, true, (132349/1000000)⟩⟩, ⟨.polynomial 13, [71, 80, 0, 2, 69, 85, 33], ⟨147, true, (147293/1000000)⟩⟩, ⟨.polynomial 14, [72, 82, 65, 92, 71, 85, 33], ⟨146, true, (2593/15625)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (2593/15625)⟩, ⟨147, true, (147293/1000000)⟩, ⟨127, true, (132349/1000000)⟩, ⟨257, true, (112929/1000000)⟩, ⟨48, true, (6269/62500)⟩, ⟨689, true, (69917/500000)⟩, ⟨168, true, (69917/500000)⟩, ⟨139, true, (100951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [98, 71, 55, 103, 91, 79, 24], ⟨37, true, (17359/125000)⟩⟩, ⟨.polynomial 16, [89, 71, 83, 74, 88, 72, 39], ⟨178, true, (138433/1000000)⟩⟩, ⟨.polynomial 17, [84, 71, 82, 73, 83, 72, 40], ⟨789, true, (112813/1000000)⟩⟩, ⟨.polynomial 18, [15, 67, 86, 14, 99, 69, 39], ⟨369, true, (20669/200000)⟩⟩, ⟨.polynomial 19, [99, 70, 96, 77, 98, 72, 40], ⟨456, true, (110613/500000)⟩⟩, ⟨.polynomial 20, [99, 69, 88, 78, 98, 71, 41], ⟨469, true, (564/3125)⟩⟩, ⟨.polynomial 21, [98, 8, 91, 74, 97, 72, 42], ⟨567, true, (148969/1000000)⟩⟩, ⟨.polynomial 22, [99, 72, 91, 75, 97, 73, 43], ⟨568, true, (180437/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (180437/1000000)⟩, ⟨567, true, (148969/1000000)⟩, ⟨469, true, (564/3125)⟩, ⟨456, true, (110613/500000)⟩, ⟨369, true, (20669/200000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨37, true, (17359/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [93, 72, 89, 74, 91, 10, 44], ⟨679, true, (54111/500000)⟩⟩, ⟨.polynomial 24, [107, 75, 65, 110, 17, 87, 40], ⟨256, true, (141801/1000000)⟩⟩, ⟨.polynomial 25, [76, 108, 99, 20, 111, 66, 46], ⟨356, true, (224461/1000000)⟩⟩, ⟨.polynomial 26, [72, 109, 93, 21, 111, 66, 31], ⟨27, true, (155487/1000000)⟩⟩, ⟨.polynomial 27, [58, 110, 94, 72, 16, 67, 32], ⟨47, true, (149183/1000000)⟩⟩, ⟨.polynomial 28, [86, 68, 14, 23, 84, 69, 34], ⟨127, true, (185537/1000000)⟩⟩, ⟨.polynomial 29, [53, 24, 75, 3, 77, 69, 34], ⟨267, true, (56033/500000)⟩⟩, ⟨.polynomial 30, [54, 75, 61, 4, 62, 70, 35], ⟨467, true, (52241/500000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (52241/500000)⟩, ⟨267, true, (56033/500000)⟩, ⟨127, true, (185537/1000000)⟩, ⟨47, true, (149183/1000000)⟩, ⟨27, true, (155487/1000000)⟩, ⟨356, true, (224461/1000000)⟩, ⟨256, true, (141801/1000000)⟩, ⟨679, true, (54111/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [4, 67, 77, 111, 98, 90, 51], ⟨457, true, (11797/100000)⟩⟩, ⟨.polynomial 32, [5, 62, 78, 110, 99, 86, 52], ⟨479, true, (11797/100000)⟩⟩, ⟨.polynomial 33, [122, 62, 28, 107, 116, 84, 55], ⟨136, true, (11821/125000)⟩⟩, ⟨.polynomial 34, [79, 101, 114, 73, 117, 65, 52], ⟨578, true, (57343/500000)⟩⟩, ⟨.polynomial 35, [124, 17, 96, 101, 120, 73, 50], ⟨279, true, (10911/100000)⟩⟩, ⟨.polynomial 36, [9, 8, 92], ⟨24, true, (39767/100000)⟩⟩, ⟨.polynomial 37, [123, 114, 12], ⟨25, true, (327801/1000000)⟩⟩, ⟨.polynomial 38, [11, 105, 84], ⟨28, true, (341487/1000000)⟩⟩]
def state4 : List Endpoint := [⟨28, true, (341487/1000000)⟩, ⟨25, true, (327801/1000000)⟩, ⟨24, true, (39767/100000)⟩, ⟨279, true, (10911/100000)⟩, ⟨578, true, (57343/500000)⟩, ⟨136, true, (11821/125000)⟩, ⟨479, true, (11797/100000)⟩, ⟨457, true, (11797/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨28, true, (341487/1000000)⟩, ⟨25, true, (327801/1000000)⟩, ⟨24, true, (39767/100000)⟩, ⟨279, true, (10911/100000)⟩, ⟨578, true, (57343/500000)⟩, ⟨136, true, (11821/125000)⟩, ⟨479, true, (11797/100000)⟩, ⟨457, true, (11797/100000)⟩, ⟨467, true, (52241/500000)⟩, ⟨267, true, (56033/500000)⟩, ⟨127, true, (185537/1000000)⟩, ⟨47, true, (149183/1000000)⟩, ⟨27, true, (155487/1000000)⟩, ⟨256, true, (141801/1000000)⟩, ⟨679, true, (54111/500000)⟩, ⟨568, true, (180437/1000000)⟩, ⟨567, true, (148969/1000000)⟩, ⟨469, true, (564/3125)⟩, ⟨456, true, (110613/500000)⟩, ⟨369, true, (20669/200000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨37, true, (17359/125000)⟩, ⟨146, true, (2593/15625)⟩, ⟨257, true, (112929/1000000)⟩, ⟨48, true, (6269/62500)⟩, ⟨689, true, (69917/500000)⟩, ⟨168, true, (69917/500000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨137, true, (72309/500000)⟩, ⟨235, true, (34073/250000)⟩, ⟨123, true, (100829/1000000)⟩, ⟨36, true, (3181/31250)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (118085579001/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 34, 35, 36, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 90, 91, 92, 94, 95, 97, 99, 100, 101, 106, 107, 108, 109, 110, 113, 116, 118, 122, 125, 126, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [22, 11, 69], ⟨34, true, (76211/200000)⟩⟩, ⟨.polynomial 40, [33, 83, 20], ⟨39, true, (298137/1000000)⟩⟩, ⟨.polynomial 41, [24, 83, 67], ⟨38, true, (40609/125000)⟩⟩, ⟨.polynomial 42, [91, 90, 21], ⟨45, true, (203613/500000)⟩⟩, ⟨.polynomial 43, [92, 90, 27], ⟨14, true, (21997/62500)⟩⟩, ⟨.polynomial 44, [93, 87, 22], ⟨49, true, (4581/12500)⟩⟩, ⟨.polynomial 45, [93, 90, 22], ⟨57, true, (334969/1000000)⟩⟩, ⟨.polynomial 46, [94, 90, 22], ⟨58, true, (366437/1000000)⟩⟩]
def state5 : List Endpoint := [⟨58, true, (366437/1000000)⟩, ⟨57, true, (334969/1000000)⟩, ⟨49, true, (4581/12500)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨38, true, (40609/125000)⟩, ⟨39, true, (298137/1000000)⟩, ⟨34, true, (76211/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [94, 91, 35], ⟨18, true, (162917/500000)⟩⟩, ⟨.polynomial 48, [93, 91, 23], ⟨79, true, (147111/500000)⟩⟩, ⟨.polynomial 49, [93, 92, 36], ⟨89, true, (162917/500000)⟩⟩, ⟨.polynomial 50, [87, 35, 18], ⟨245, true, (323899/1000000)⟩⟩, ⟨.polynomial 51, [88, 21, 20], ⟨246, true, (77387/250000)⟩⟩, ⟨.polynomial 52, [89, 16, 19], ⟨249, true, (4001/12500)⟩⟩, ⟨.polynomial 53, [38, 85, 18], ⟨258, true, (64123/200000)⟩⟩, ⟨.polynomial 54, [25, 86, 36], ⟨128, true, (41697/100000)⟩⟩]
def state6 : List Endpoint := [⟨128, true, (41697/100000)⟩, ⟨258, true, (64123/200000)⟩, ⟨249, true, (4001/12500)⟩, ⟨246, true, (77387/250000)⟩, ⟨245, true, (323899/1000000)⟩, ⟨89, true, (162917/500000)⟩, ⟨79, true, (147111/500000)⟩, ⟨18, true, (162917/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [25, 87, 68], ⟨268, true, (149033/500000)⟩⟩, ⟨.polynomial 56, [88, 20, 37], ⟨289, true, (314923/1000000)⟩⟩, ⟨.polynomial 57, [87, 84, 25], ⟨345, true, (30397/100000)⟩⟩, ⟨.polynomial 58, [88, 83, 25], ⟨349, true, (30397/100000)⟩⟩, ⟨.polynomial 59, [86, 85, 24], ⟨358, true, (150343/500000)⟩⟩, ⟨.polynomial 60, [50, 86, 42], ⟨138, true, (376051/1000000)⟩⟩, ⟨.polynomial 61, [12, 69], ⟨279, true, (3217/25000)⟩⟩, ⟨.polynomial 62, [114], ⟨15, true, (279/1000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (279/1000)⟩, ⟨279, true, (3217/25000)⟩, ⟨138, true, (376051/1000000)⟩, ⟨358, true, (150343/500000)⟩, ⟨349, true, (30397/100000)⟩, ⟨345, true, (30397/100000)⟩, ⟨289, true, (314923/1000000)⟩, ⟨268, true, (149033/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [76, 101, 36, 37, 75, 69], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [77, 102, 37, 38, 23, 105, 94], ⟨378, true, (31063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [78, 103, 38, 39, 3, 101, 90], ⟨157, true, (178923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [77, 100, 114, 118, 117, 58, 95], ⟨356, true, (34127/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [78, 101, 115, 119, 51, 109, 58], ⟨367, true, (113919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [79, 102, 116, 120, 28, 108, 58], ⟨369, true, (34681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [80, 103, 117, 121, 27, 19, 94], ⟨456, true, (113693/500000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (113693/500000)⟩, ⟨369, true, (34681/250000)⟩, ⟨367, true, (113919/1000000)⟩, ⟨356, true, (34127/125000)⟩, ⟨157, true, (178923/1000000)⟩, ⟨378, true, (31063/250000)⟩, ⟨57, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [81, 104, 118, 122, 27, 109], ⟨146, true, (88089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [82, 105, 119, 123, 58, 108, 93], ⟨468, true, (94567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [83, 106, 120, 124, 28, 20, 93], ⟨469, true, (200409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [84, 107, 121, 125, 28, 59, 7], ⟨567, true, (34947/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [85, 108, 122, 126, 28, 21, 92], ⟨568, true, (134913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [86, 109, 123, 127, 28, 21], ⟨168, true, (15939/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [87, 110, 124, 128, 28, 15, 92], ⟨679, true, (71917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [88, 111, 125, 129, 28, 21, 92], ⟨689, true, (190581/1000000)⟩⟩]
def state9 : List Endpoint := [⟨689, true, (190581/1000000)⟩, ⟨679, true, (71917/500000)⟩, ⟨168, true, (15939/100000)⟩, ⟨568, true, (134913/500000)⟩, ⟨567, true, (34947/200000)⟩, ⟨469, true, (200409/1000000)⟩, ⟨468, true, (94567/1000000)⟩, ⟨146, true, (88089/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨689, true, (190581/1000000)⟩, ⟨679, true, (71917/500000)⟩, ⟨168, true, (15939/100000)⟩, ⟨568, true, (134913/500000)⟩, ⟨567, true, (34947/200000)⟩, ⟨469, true, (200409/1000000)⟩, ⟨468, true, (94567/1000000)⟩, ⟨146, true, (88089/500000)⟩, ⟨456, true, (113693/500000)⟩, ⟨369, true, (34681/250000)⟩, ⟨367, true, (113919/1000000)⟩, ⟨356, true, (34127/125000)⟩, ⟨378, true, (31063/250000)⟩, ⟨57, false, (597/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨138, true, (376051/1000000)⟩, ⟨358, true, (150343/500000)⟩, ⟨349, true, (30397/100000)⟩, ⟨345, true, (30397/100000)⟩, ⟨289, true, (314923/1000000)⟩, ⟨268, true, (149033/500000)⟩, ⟨128, true, (41697/100000)⟩, ⟨246, true, (77387/250000)⟩, ⟨58, true, (366437/1000000)⟩, ⟨49, true, (4581/12500)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨38, true, (40609/125000)⟩, ⟨34, true, (76211/200000)⟩, ⟨28, true, (341487/1000000)⟩, ⟨25, true, (327801/1000000)⟩, ⟨24, true, (39767/100000)⟩, ⟨136, true, (11821/125000)⟩, ⟨127, true, (185537/1000000)⟩, ⟨47, true, (149183/1000000)⟩, ⟨27, true, (155487/1000000)⟩, ⟨256, true, (141801/1000000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨37, true, (17359/125000)⟩, ⟨257, true, (112929/1000000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨235, true, (34073/250000)⟩, ⟨123, true, (100829/1000000)⟩, ⟨36, true, (3181/31250)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (118085579001/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 32, 34, 35, 36, 37, 39, 40, 41, 42, 45, 50, 51, 52, 53, 61, 62, 64, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [59, 78, 87, 36, 94, 23, 6], ⟨467, true, (64619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [59, 12, 94, 45, 16, 75], ⟨156, true, (33329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 13, 95, 46, 93, 43, 65], ⟨169, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,3, true⟩, [60, 15, 90, 42, 60], ⟨37, false, (354513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [61, 16, 91, 43, 31, 23, 74], ⟨457, true, (489/2500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [62, 17, 92, 44, 31, 82, 73], ⟨147, true, (102647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [63, 18, 93, 45, 31, 24, 71], ⟨479, true, (37349/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [64, 19, 94, 46, 22, 81, 71], ⟨157, true, (10589/40000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (10589/40000)⟩, ⟨479, true, (37349/200000)⟩, ⟨147, true, (102647/500000)⟩, ⟨457, true, (489/2500)⟩, ⟨37, false, (354513/1000000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨156, true, (33329/250000)⟩, ⟨467, true, (64619/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,8, true⟩, [65, 20, 95, 47, 32, 25], ⟨578, true, (128539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [65, 17, 102, 103, 41, 40], ⟨26, true, (4889/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [66, 18, 103, 104, 39, 105], ⟨36, true, (115023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [67, 19, 104, 105, 66, 82], ⟨146, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [67, 19, 104, 106, 99, 78, 50], ⟨678, true, (98611/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [26, 17, 103, 106, 109, 55, 99], ⟨236, true, (99743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [65, 8, 48, 97, 75, 70, 29], ⟨57, false, (117437/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,2, false⟩, [63, 6, 27, 88, 111, 46, 45], ⟨27, true, (191479/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (191479/1000000)⟩, ⟨57, false, (117437/200000)⟩, ⟨236, true, (99743/1000000)⟩, ⟨678, true, (98611/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨36, true, (115023/1000000)⟩, ⟨26, true, (4889/50000)⟩, ⟨578, true, (128539/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,3, false⟩, [64, 7, 28, 89, 111, 44], ⟨37, true, (41863/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [65, 8, 29, 90, 60, 98, 39], ⟨127, true, (6213/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [66, 9, 30, 91, 102, 98, 38], ⟨279, true, (65937/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, true⟩, [67, 10, 31, 92, 93, 35], ⟨137, true, (42061/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,8, false⟩, [68, 11, 32, 93, 68], ⟨578, false, (313659/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,6, false⟩, [69, 12, 33, 94, 54, 19, 23], ⟨167, true, (114991/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [69, 60, 34, 2, 8, 101, 43], ⟨267, true, (72177/500000)⟩⟩, ⟨.polynomial 64, [7, 58, 106], ⟨24, true, (216831/500000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (216831/500000)⟩, ⟨267, true, (72177/500000)⟩, ⟨167, true, (114991/1000000)⟩, ⟨578, false, (313659/1000000)⟩, ⟨137, true, (42061/250000)⟩, ⟨279, true, (65937/500000)⟩, ⟨127, true, (6213/31250)⟩, ⟨37, true, (41863/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨24, true, (216831/500000)⟩, ⟨267, true, (72177/500000)⟩, ⟨167, true, (114991/1000000)⟩, ⟨578, false, (313659/1000000)⟩, ⟨137, true, (42061/250000)⟩, ⟨279, true, (65937/500000)⟩, ⟨127, true, (6213/31250)⟩, ⟨37, true, (41863/250000)⟩, ⟨27, true, (191479/1000000)⟩, ⟨57, false, (117437/200000)⟩, ⟨236, true, (99743/1000000)⟩, ⟨678, true, (98611/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨36, true, (115023/1000000)⟩, ⟨26, true, (4889/50000)⟩, ⟨578, true, (128539/1000000)⟩, ⟨157, true, (10589/40000)⟩, ⟨479, true, (37349/200000)⟩, ⟨147, true, (102647/500000)⟩, ⟨457, true, (489/2500)⟩, ⟨37, false, (354513/1000000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨467, true, (64619/500000)⟩, ⟨689, true, (190581/1000000)⟩, ⟨679, true, (71917/500000)⟩, ⟨168, true, (15939/100000)⟩, ⟨568, true, (134913/500000)⟩, ⟨567, true, (34947/200000)⟩, ⟨469, true, (200409/1000000)⟩, ⟨146, true, (88089/500000)⟩, ⟨456, true, (113693/500000)⟩, ⟨369, true, (34681/250000)⟩, ⟨367, true, (113919/1000000)⟩, ⟨356, true, (34127/125000)⟩, ⟨378, true, (31063/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨136, true, (11821/125000)⟩, ⟨47, true, (149183/1000000)⟩, ⟨256, true, (141801/1000000)⟩, ⟨178, true, (138433/1000000)⟩, ⟨257, true, (112929/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 57, 59, 61, 62, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [14, 85, 39], ⟨25, true, (332581/1000000)⟩⟩, ⟨.polynomial 0, [15, 85, 74], ⟨12, true, (14189/50000)⟩⟩, ⟨.polynomial 66, [10, 81, 74], ⟨28, true, (377479/1000000)⟩⟩, ⟨.polynomial 67, [10, 41, 74], ⟨34, true, (81927/200000)⟩⟩, ⟨.polynomial 68, [17, 89, 37], ⟨35, true, (481039/1000000)⟩⟩, ⟨.polynomial 69, [18, 89, 42], ⟨13, true, (302591/1000000)⟩⟩, ⟨.polynomial 1, [13, 85, 40], ⟨38, true, (6011/15625)⟩⟩, ⟨.polynomial 70, [20, 87, 38], ⟨39, true, (346747/1000000)⟩⟩]
def state13 : List Endpoint := [⟨39, true, (346747/1000000)⟩, ⟨38, true, (6011/15625)⟩, ⟨13, true, (302591/1000000)⟩, ⟨35, true, (481039/1000000)⟩, ⟨34, true, (81927/200000)⟩, ⟨28, true, (377479/1000000)⟩, ⟨12, true, (14189/50000)⟩, ⟨25, true, (332581/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [94, 93, 38], ⟨45, true, (206693/500000)⟩⟩, ⟨.polynomial 72, [95, 93, 38], ⟨14, true, (181089/500000)⟩⟩, ⟨.polynomial 73, [96, 90, 38], ⟨49, true, (386409/1000000)⟩⟩, ⟨.polynomial 74, [96, 93, 38], ⟨57, true, (72147/200000)⟩⟩, ⟨.polynomial 75, [97, 93, 38], ⟨58, true, (227913/500000)⟩⟩, ⟨.polynomial 76, [97, 95, 15], ⟨17, true, (300991/1000000)⟩⟩, ⟨.polynomial 77, [98, 95, 39], ⟨18, true, (34539/100000)⟩⟩, ⟨.polynomial 78, [97, 95, 39], ⟨79, true, (164917/500000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (164917/500000)⟩, ⟨18, true, (34539/100000)⟩, ⟨17, true, (300991/1000000)⟩, ⟨58, true, (227913/500000)⟩, ⟨57, true, (72147/200000)⟩, ⟨49, true, (386409/1000000)⟩, ⟨14, true, (181089/500000)⟩, ⟨45, true, (206693/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [97, 96, 39], ⟨89, true, (376581/1000000)⟩⟩, ⟨.polynomial 80, [93, 58, 36], ⟨245, true, (401529/1000000)⟩⟩, ⟨.polynomial 81, [94, 24, 36], ⟨124, true, (49711/100000)⟩⟩, ⟨.polynomial 82, [95, 20, 41], ⟨246, true, (5728/15625)⟩⟩, ⟨.polynomial 83, [96, 25, 37], ⟨249, true, (411619/1000000)⟩⟩, ⟨.polynomial 84, [27, 93, 61], ⟨128, true, (430249/1000000)⟩⟩, ⟨.polynomial 85, [23, 94, 33], ⟨268, true, (67193/200000)⟩⟩, ⟨.polynomial 86, [94, 91, 42], ⟨345, true, (477/1250)⟩⟩]
def state15 : List Endpoint := [⟨345, true, (477/1250)⟩, ⟨268, true, (67193/200000)⟩, ⟨128, true, (430249/1000000)⟩, ⟨249, true, (411619/1000000)⟩, ⟨246, true, (5728/15625)⟩, ⟨124, true, (49711/100000)⟩, ⟨245, true, (401529/1000000)⟩, ⟨89, true, (376581/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [92, 58, 39], ⟨358, true, (345791/1000000)⟩⟩, ⟨.polynomial 87, [29, 59, 65], ⟨138, true, (430929/1000000)⟩⟩, ⟨.polynomial 88, [58, 60, 37], ⟨368, true, (168391/500000)⟩⟩, ⟨.polynomial 89, [27, 112, 26, 113, 80], ⟨26, true, (25819/250000)⟩⟩, ⟨.polynomial 3, [24, 113, 23, 114, 81], ⟨36, true, (120047/1000000)⟩⟩, ⟨.polynomial 5, [116, 97, 24, 107, 49], ⟨235, true, (37647/250000)⟩⟩, ⟨.polynomial 90, [117, 34, 24, 108, 50], ⟨123, true, (61757/500000)⟩⟩, ⟨.polynomial 91, [118, 98, 23, 109, 51], ⟨239, true, (115359/1000000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (115359/1000000)⟩, ⟨123, true, (61757/500000)⟩, ⟨235, true, (37647/250000)⟩, ⟨36, true, (120047/1000000)⟩, ⟨26, true, (25819/250000)⟩, ⟨368, true, (168391/500000)⟩, ⟨138, true, (430929/1000000)⟩, ⟨358, true, (345791/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [27, 66, 25, 100, 77], ⟨37, true, (179969/1000000)⟩⟩, ⟨.polynomial 93, [3, 103, 110, 9, 78], ⟨234, true, (93223/1000000)⟩⟩, ⟨.polynomial 94, [103, 68, 102, 8, 79], ⟨137, true, (177857/1000000)⟩⟩, ⟨.polynomial 95, [68, 69, 103, 8, 80], ⟨367, true, (122889/1000000)⟩⟩, ⟨.polynomial 96, [27, 95, 72, 100, 78], ⟨59, true, (114457/1000000)⟩⟩, ⟨.polynomial 97, [19, 96, 111, 101, 79], ⟨259, true, (5657/50000)⟩⟩, ⟨.polynomial 98, [14, 97, 107, 102, 80], ⟨359, true, (135391/1000000)⟩⟩, ⟨.polynomial 7, [33, 98, 122, 108, 89], ⟨139, true, (4171/40000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (4171/40000)⟩, ⟨359, true, (135391/1000000)⟩, ⟨259, true, (5657/50000)⟩, ⟨59, true, (114457/1000000)⟩, ⟨367, true, (122889/1000000)⟩, ⟨137, true, (177857/1000000)⟩, ⟨234, true, (93223/1000000)⟩, ⟨37, true, (179969/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨139, true, (4171/40000)⟩, ⟨359, true, (135391/1000000)⟩, ⟨259, true, (5657/50000)⟩, ⟨59, true, (114457/1000000)⟩, ⟨367, true, (122889/1000000)⟩, ⟨137, true, (177857/1000000)⟩, ⟨234, true, (93223/1000000)⟩, ⟨37, true, (179969/1000000)⟩, ⟨239, true, (115359/1000000)⟩, ⟨123, true, (61757/500000)⟩, ⟨235, true, (37647/250000)⟩, ⟨36, true, (120047/1000000)⟩, ⟨26, true, (25819/250000)⟩, ⟨368, true, (168391/500000)⟩, ⟨138, true, (430929/1000000)⟩, ⟨358, true, (345791/1000000)⟩, ⟨345, true, (477/1250)⟩, ⟨268, true, (67193/200000)⟩, ⟨128, true, (430249/1000000)⟩, ⟨249, true, (411619/1000000)⟩, ⟨246, true, (5728/15625)⟩, ⟨124, true, (49711/100000)⟩, ⟨245, true, (401529/1000000)⟩, ⟨89, true, (376581/1000000)⟩, ⟨79, true, (164917/500000)⟩, ⟨18, true, (34539/100000)⟩, ⟨17, true, (300991/1000000)⟩, ⟨58, true, (227913/500000)⟩, ⟨57, true, (72147/200000)⟩, ⟨49, true, (386409/1000000)⟩, ⟨14, true, (181089/500000)⟩, ⟨45, true, (206693/500000)⟩, ⟨38, true, (6011/15625)⟩, ⟨35, true, (481039/1000000)⟩, ⟨28, true, (377479/1000000)⟩, ⟨12, true, (14189/50000)⟩, ⟨24, true, (216831/500000)⟩, ⟨267, true, (72177/500000)⟩, ⟨578, false, (313659/1000000)⟩, ⟨57, false, (117437/200000)⟩, ⟨236, true, (99743/1000000)⟩, ⟨678, true, (98611/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨157, true, (10589/40000)⟩, ⟨479, true, (37349/200000)⟩, ⟨147, true, (102647/500000)⟩, ⟨457, true, (489/2500)⟩, ⟨169, true, (93843/1000000)⟩, ⟨568, true, (134913/500000)⟩, ⟨369, true, (34681/250000)⟩, ⟨356, true, (34127/125000)⟩, ⟨378, true, (31063/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 40, 41, 43, 49, 50, 51, 52, 56, 57, 58, 59, 61, 66, 71, 73, 74, 75, 76, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 99, [21, 47, 81, 73, 42], ⟨129, true, (324/3125)⟩⟩, ⟨.polynomial 100, [29, 73, 88, 47, 39], ⟨47, true, (164953/1000000)⟩⟩, ⟨.polynomial 10, [29, 74, 89, 77, 40], ⟨48, true, (162727/1000000)⟩⟩, ⟨.polynomial 101, [83, 73, 17, 78, 59], ⟨148, true, (56523/500000)⟩⟩, ⟨.polynomial 102, [79, 45, 76, 52, 42], ⟨468, true, (109241/1000000)⟩⟩, ⟨.polynomial 103, [86, 34, 52, 41, 4, 99, 67], ⟨269, true, (7161/62500)⟩⟩, ⟨.polynomial 104, [15, 99, 87, 39, 46, 59, 73], ⟨136, true, (60907/500000)⟩⟩, ⟨.polynomial 105, [28, 100, 88, 38, 27, 60, 74], ⟨146, true, (270949/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (270949/1000000)⟩, ⟨136, true, (60907/500000)⟩, ⟨269, true, (7161/62500)⟩, ⟨468, true, (109241/1000000)⟩, ⟨148, true, (56523/500000)⟩, ⟨48, true, (162727/1000000)⟩, ⟨47, true, (164953/1000000)⟩, ⟨129, true, (324/3125)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 106, [89, 35, 25, 61, 26, 101, 75], ⟨168, true, (127637/500000)⟩⟩, ⟨.polynomial 107, [15, 96, 93, 41, 95, 6, 74], ⟨347, true, (13241/125000)⟩⟩, ⟨.polynomial 11, [20, 97, 88, 44, 96, 37, 74], ⟨257, true, (80017/500000)⟩⟩, ⟨.polynomial 108, [97, 34, 88, 45, 19, 98, 75], ⟨279, true, (70707/500000)⟩⟩, ⟨.polynomial 109, [40, 95, 99, 34, 39, 96, 80], ⟨578, true, (164177/1000000)⟩⟩, ⟨.polynomial 16, [39, 96, 100, 34, 38, 97, 81], ⟨178, true, (77061/500000)⟩⟩, ⟨.polynomial 17, [101, 33, 37, 98, 38, 97, 82], ⟨789, true, (150691/1000000)⟩⟩, ⟨.polynomial 19, [46, 96, 108, 36, 109, 97, 81], ⟨456, true, (64019/250000)⟩⟩]
def state19 : List Endpoint := [⟨456, true, (64019/250000)⟩, ⟨789, true, (150691/1000000)⟩, ⟨178, true, (77061/500000)⟩, ⟨578, true, (164177/1000000)⟩, ⟨279, true, (70707/500000)⟩, ⟨257, true, (80017/500000)⟩, ⟨347, true, (13241/125000)⟩, ⟨168, true, (127637/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [110, 15, 104, 37, 45, 97, 82], ⟨469, true, (26479/125000)⟩⟩, ⟨.polynomial 110, [70, 34, 87, 29, 44, 98, 77], ⟨256, true, (210189/1000000)⟩⟩, ⟨.polynomial 111, [93, 104, 33, 102, 98, 7, 75], ⟨278, true, (98991/1000000)⟩⟩, ⟨.polynomial 112, [55, 97, 103, 52, 17, 29, 76], ⟨27, true, (195361/1000000)⟩⟩, ⟨.polynomial 27, [92, 53, 107, 36, 17, 98, 76], ⟨47, true, (89807/500000)⟩⟩, ⟨.polynomial 28, [42, 99, 66, 31, 105, 100, 78], ⟨127, true, (209437/1000000)⟩⟩, ⟨.polynomial 113, [8, 38, 94, 101, 18, 100, 78], ⟨147, true, (103601/500000)⟩⟩, ⟨.polynomial 30, [64, 39, 95, 73, 18, 101, 79], ⟨467, true, (68919/500000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (68919/500000)⟩, ⟨147, true, (103601/500000)⟩, ⟨127, true, (209437/1000000)⟩, ⟨47, true, (89807/500000)⟩, ⟨27, true, (195361/1000000)⟩, ⟨278, true, (98991/1000000)⟩, ⟨256, true, (210189/1000000)⟩, ⟨469, true, (26479/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 114, [98, 31, 27, 14, 53, 102, 87], ⟨379, true, (93909/1000000)⟩⟩, ⟨.polynomial 115, [120, 97, 110, 4, 57, 109, 90], ⟨347, true, (108683/1000000)⟩⟩, ⟨.polynomial 116, [19, 13, 17, 104, 39, 69, 81], ⟨567, true, (963/5000)⟩⟩, ⟨.polynomial 117, [48, 114, 57, 8, 62, 99, 95], ⟨178, true, (15721/100000)⟩⟩, ⟨.polynomial 36, [8, 7, 112], ⟨24, true, (18719/40000)⟩⟩, ⟨.polynomial 37, [41, 122, 11], ⟨25, true, (81293/200000)⟩⟩, ⟨.polynomial 118, [42, 122, 111], ⟨12, true, (72319/250000)⟩⟩, ⟨.polynomial 38, [11, 118, 12], ⟨28, true, (48419/125000)⟩⟩]
def state21 : List Endpoint := [⟨28, true, (48419/125000)⟩, ⟨12, true, (72319/250000)⟩, ⟨25, true, (81293/200000)⟩, ⟨24, true, (18719/40000)⟩, ⟨178, true, (15721/100000)⟩, ⟨567, true, (963/5000)⟩, ⟨347, true, (108683/1000000)⟩, ⟨379, true, (93909/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨28, true, (48419/125000)⟩, ⟨12, true, (72319/250000)⟩, ⟨25, true, (81293/200000)⟩, ⟨24, true, (18719/40000)⟩, ⟨178, true, (15721/100000)⟩, ⟨567, true, (963/5000)⟩, ⟨347, true, (108683/1000000)⟩, ⟨379, true, (93909/1000000)⟩, ⟨467, true, (68919/500000)⟩, ⟨147, true, (103601/500000)⟩, ⟨127, true, (209437/1000000)⟩, ⟨47, true, (89807/500000)⟩, ⟨27, true, (195361/1000000)⟩, ⟨278, true, (98991/1000000)⟩, ⟨256, true, (210189/1000000)⟩, ⟨469, true, (26479/125000)⟩, ⟨456, true, (64019/250000)⟩, ⟨789, true, (150691/1000000)⟩, ⟨578, true, (164177/1000000)⟩, ⟨279, true, (70707/500000)⟩, ⟨257, true, (80017/500000)⟩, ⟨168, true, (127637/500000)⟩, ⟨146, true, (270949/1000000)⟩, ⟨136, true, (60907/500000)⟩, ⟨269, true, (7161/62500)⟩, ⟨148, true, (56523/500000)⟩, ⟨48, true, (162727/1000000)⟩, ⟨129, true, (324/3125)⟩, ⟨139, true, (4171/40000)⟩, ⟨359, true, (135391/1000000)⟩, ⟨259, true, (5657/50000)⟩, ⟨367, true, (122889/1000000)⟩, ⟨137, true, (177857/1000000)⟩, ⟨37, true, (179969/1000000)⟩, ⟨239, true, (115359/1000000)⟩, ⟨123, true, (61757/500000)⟩, ⟨235, true, (37647/250000)⟩, ⟨36, true, (120047/1000000)⟩, ⟨26, true, (25819/250000)⟩, ⟨58, true, (227913/500000)⟩, ⟨267, true, (72177/500000)⟩, ⟨578, false, (313659/1000000)⟩, ⟨57, false, (117437/200000)⟩, ⟨678, true, (98611/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨157, true, (10589/40000)⟩, ⟨479, true, (37349/200000)⟩, ⟨457, true, (489/2500)⟩, ⟨369, true, (34681/250000)⟩, ⟨356, true, (34127/125000)⟩, ⟨378, true, (31063/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 59, 69, 70, 71, 73, 74, 75, 76, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [33, 11, 6], ⟨34, true, (234133/500000)⟩⟩, ⟨.polynomial 119, [38, 92, 50], ⟨35, true, (486063/1000000)⟩⟩, ⟨.polynomial 40, [39, 88, 50], ⟨39, true, (351771/1000000)⟩⟩, ⟨.polynomial 41, [36, 88, 53], ⟨38, true, (397221/1000000)⟩⟩, ⟨.polynomial 42, [96, 95, 20], ⟨45, true, (110519/250000)⟩⟩, ⟨.polynomial 43, [97, 95, 27], ⟨14, true, (456949/1000000)⟩⟩, ⟨.polynomial 44, [98, 92, 21], ⟨49, true, (49729/125000)⟩⟩, ⟨.polynomial 120, [59, 58, 75], ⟨59, true, (123/1000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (123/1000)⟩, ⟨49, true, (49729/125000)⟩, ⟨14, true, (456949/1000000)⟩, ⟨45, true, (110519/250000)⟩, ⟨38, true, (397221/1000000)⟩, ⟨39, true, (351771/1000000)⟩, ⟨35, true, (486063/1000000)⟩, ⟨34, true, (234133/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [99, 96, 13], ⟨57, true, (1893/5000)⟩⟩, ⟨.polynomial 121, [51, 94, 50], ⟨58, false, (201961/250000)⟩⟩, ⟨.polynomial 47, [100, 97, 31], ⟨18, true, (220637/500000)⟩⟩, ⟨.polynomial 50, [93, 31, 58], ⟨245, true, (224317/500000)⟩⟩, ⟨.polynomial 51, [94, 52, 20], ⟨246, true, (46899/125000)⟩⟩, ⟨.polynomial 52, [95, 32, 59], ⟨249, true, (421159/1000000)⟩⟩, ⟨.polynomial 53, [34, 27, 32], ⟨258, true, (211601/500000)⟩⟩, ⟨.polynomial 54, [25, 28, 19], ⟨128, true, (232819/500000)⟩⟩]
def state23 : List Endpoint := [⟨128, true, (232819/500000)⟩, ⟨258, true, (211601/500000)⟩, ⟨249, true, (421159/1000000)⟩, ⟨246, true, (46899/125000)⟩, ⟨245, true, (224317/500000)⟩, ⟨18, true, (220637/500000)⟩, ⟨58, false, (201961/250000)⟩, ⟨57, true, (1893/5000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 55, [56, 29, 59], ⟨268, true, (85489/250000)⟩⟩, ⟨.polynomial 57, [23, 93, 64], ⟨345, true, (397283/1000000)⟩⟩, ⟨.polynomial 122, [24, 50, 27], ⟨134, true, (246871/500000)⟩⟩, ⟨.polynomial 58, [25, 26, 65], ⟨349, true, (389337/1000000)⟩⟩, ⟨.polynomial 59, [96, 70, 38], ⟨358, true, (381429/1000000)⟩⟩, ⟨.polynomial 60, [53, 71, 25], ⟨138, true, (459319/1000000)⟩⟩, ⟨.polynomial 123, [53, 72, 65], ⟨368, true, (43219/125000)⟩⟩, ⟨.polynomial 124, [73, 30, 40], ⟨389, true, (92213/250000)⟩⟩]
def state24 : List Endpoint := [⟨389, true, (92213/250000)⟩, ⟨368, true, (43219/125000)⟩, ⟨138, true, (459319/1000000)⟩, ⟨358, true, (381429/1000000)⟩, ⟨349, true, (389337/1000000)⟩, ⟨134, true, (246871/500000)⟩, ⟨345, true, (397283/1000000)⟩, ⟨268, true, (85489/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [25], ⟨15, true, (72319/250000)⟩⟩, ⟨.polynomial 125, [6], ⟨145, false, (253129/500000)⟩⟩, ⟨.polynomial 126, [8], ⟨135, false, (602717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [94, 109, 38, 39, 23, 110, 105], ⟨378, true, (134003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [94, 42, 119, 66, 54, 109, 102], ⟨468, true, (357/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [95, 43, 120, 67, 118, 56, 97], ⟨169, true, (94439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [95, 109, 120, 68, 28, 66, 107], ⟨356, true, (145461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [96, 110, 121, 69, 28, 65, 59], ⟨369, true, (1997/12500)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (1997/12500)⟩, ⟨356, true, (145461/500000)⟩, ⟨169, true, (94439/1000000)⟩, ⟨468, true, (357/3125)⟩, ⟨378, true, (134003/1000000)⟩, ⟨135, false, (602717/1000000)⟩, ⟨145, false, (253129/500000)⟩, ⟨15, true, (72319/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [97, 111, 122, 70, 27, 20, 107], ⟨456, true, (26163/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [98, 112, 123, 71, 26, 19, 105], ⟨469, true, (114413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [99, 113, 124, 72, 25, 54, 79], ⟨567, true, (5797/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [100, 114, 125, 73, 74, 20, 104], ⟨568, true, (15551/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [100, 49, 121, 48, 128, 23, 7], ⟨467, true, (29407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,3, true⟩, [100, 9, 122, 70, 100], ⟨37, false, (172381/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [101, 10, 123, 71, 33, 20, 112], ⟨457, true, (14019/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [102, 11, 124, 72, 33, 20, 64], ⟨147, true, (255567/1000000)⟩⟩]
def state26 : List Endpoint := [⟨147, true, (255567/1000000)⟩, ⟨457, true, (14019/62500)⟩, ⟨37, false, (172381/500000)⟩, ⟨467, true, (29407/200000)⟩, ⟨568, true, (15551/50000)⟩, ⟨567, true, (5797/25000)⟩, ⟨469, true, (114413/500000)⟩, ⟨456, true, (26163/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨147, true, (255567/1000000)⟩, ⟨457, true, (14019/62500)⟩, ⟨37, false, (172381/500000)⟩, ⟨467, true, (29407/200000)⟩, ⟨568, true, (15551/50000)⟩, ⟨567, true, (5797/25000)⟩, ⟨469, true, (114413/500000)⟩, ⟨456, true, (26163/100000)⟩, ⟨369, true, (1997/12500)⟩, ⟨356, true, (145461/500000)⟩, ⟨169, true, (94439/1000000)⟩, ⟨378, true, (134003/1000000)⟩, ⟨135, false, (602717/1000000)⟩, ⟨145, false, (253129/500000)⟩, ⟨15, true, (72319/250000)⟩, ⟨389, true, (92213/250000)⟩, ⟨368, true, (43219/125000)⟩, ⟨138, true, (459319/1000000)⟩, ⟨358, true, (381429/1000000)⟩, ⟨349, true, (389337/1000000)⟩, ⟨268, true, (85489/250000)⟩, ⟨128, true, (232819/500000)⟩, ⟨249, true, (421159/1000000)⟩, ⟨18, true, (220637/500000)⟩, ⟨58, false, (201961/250000)⟩, ⟨59, true, (123/1000)⟩, ⟨49, true, (49729/125000)⟩, ⟨14, true, (456949/1000000)⟩, ⟨38, true, (397221/1000000)⟩, ⟨35, true, (486063/1000000)⟩, ⟨34, true, (234133/500000)⟩, ⟨28, true, (48419/125000)⟩, ⟨25, true, (81293/200000)⟩, ⟨24, true, (18719/40000)⟩, ⟨347, true, (108683/1000000)⟩, ⟨127, true, (209437/1000000)⟩, ⟨47, true, (89807/500000)⟩, ⟨278, true, (98991/1000000)⟩, ⟨256, true, (210189/1000000)⟩, ⟨789, true, (150691/1000000)⟩, ⟨257, true, (80017/500000)⟩, ⟨146, true, (270949/1000000)⟩, ⟨136, true, (60907/500000)⟩, ⟨269, true, (7161/62500)⟩, ⟨148, true, (56523/500000)⟩, ⟨359, true, (135391/1000000)⟩, ⟨259, true, (5657/50000)⟩, ⟨37, true, (179969/1000000)⟩, ⟨239, true, (115359/1000000)⟩, ⟨123, true, (61757/500000)⟩, ⟨235, true, (37647/250000)⟩, ⟨58, true, (227913/500000)⟩, ⟨57, false, (117437/200000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 30, 32, 33, 34, 36, 38, 39, 40, 42, 43, 46, 50, 51, 53, 54, 57, 60, 62, 63, 64, 65, 69, 70, 73, 74, 75, 76, 79, 82, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [64, 11, 85, 47, 26, 19, 71], ⟨479, true, (212643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [65, 12, 86, 48, 15, 79, 71], ⟨157, true, (53647/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,8, true⟩, [66, 13, 87, 49, 53, 20], ⟨578, true, (168871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 1,8, true⟩, [67, 14, 88, 50, 26, 20], ⟨178, true, (17813/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [67, 11, 94, 95, 37, 36], ⟨26, true, (117859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 12, 95, 96, 35, 34], ⟨36, true, (64313/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [69, 13, 96, 97, 33, 20], ⟨16, true, (50289/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 1,8, false⟩, [70, 14, 97, 98, 67, 51, 77], ⟨168, false, (31617/62500)⟩⟩]
def state27 : List Endpoint := [⟨168, false, (31617/62500)⟩, ⟨16, true, (50289/500000)⟩, ⟨36, true, (64313/500000)⟩, ⟨26, true, (117859/1000000)⟩, ⟨178, true, (17813/100000)⟩, ⟨578, true, (168871/1000000)⟩, ⟨157, true, (53647/200000)⟩, ⟨479, true, (212643/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [70, 49, 1, 99, 93, 80, 4], ⟨678, true, (51757/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [61, 14, 97, 99, 101, 59, 93], ⟨236, true, (2553/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [34, 14, 97, 100, 74, 66], ⟨368, false, (12531/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [70, 11, 46, 93, 78, 74, 25], ⟨57, false, (117219/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [69, 13, 89, 46, 60, 34, 58], ⟨279, true, (164943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, true⟩, [70, 14, 90, 47, 25, 26], ⟨157, false, (7349/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,2, false⟩, [70, 11, 25, 91, 106, 46, 45], ⟨27, true, (223681/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, false⟩, [71, 12, 26, 92, 44, 43], ⟨37, true, (24033/125000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (24033/125000)⟩, ⟨27, true, (223681/1000000)⟩, ⟨157, false, (7349/15625)⟩, ⟨279, true, (164943/1000000)⟩, ⟨57, false, (117219/200000)⟩, ⟨368, false, (12531/25000)⟩, ⟨236, true, (2553/25000)⟩, ⟨678, true, (51757/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [72, 13, 27, 93, 65, 97, 37], ⟨127, true, (223671/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [73, 14, 28, 94, 7, 55, 37], ⟨267, true, (171409/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, true⟩, [74, 15, 29, 95, 96, 35], ⟨137, true, (11929/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,6, true⟩, [75, 16, 30, 96, 28, 35], ⟨367, true, (66997/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,9, true⟩, [76, 17, 31, 97, 65, 35], ⟨379, true, (19757/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,8, false⟩, [77, 18, 32, 98, 77], ⟨578, false, (75977/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,1, false⟩, [11, 13, 33, 2, 64, 77], ⟨137, false, (41309/125000)⟩⟩, ⟨.polynomial 64, [8, 59, 105], ⟨24, true, (99259/200000)⟩⟩]
def state29 : List Endpoint := [⟨24, true, (99259/200000)⟩, ⟨137, false, (41309/125000)⟩, ⟨578, false, (75977/250000)⟩, ⟨379, true, (19757/200000)⟩, ⟨367, true, (66997/500000)⟩, ⟨137, true, (11929/62500)⟩, ⟨267, true, (171409/1000000)⟩, ⟨127, true, (223671/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [19, 114, 62], ⟨25, true, (52631/125000)⟩⟩, ⟨.polynomial 0, [20, 18, 105], ⟨12, true, (311437/1000000)⟩⟩, ⟨.polynomial 66, [11, 111, 63], ⟨28, true, (51959/125000)⟩⟩, ⟨.polynomial 127, [22, 113, 70], ⟨29, true, (65087/200000)⟩⟩, ⟨.polynomial 67, [12, 64, 62], ⟨34, true, (480561/1000000)⟩⟩, ⟨.polynomial 68, [23, 119, 38], ⟨35, true, (128137/250000)⟩⟩, ⟨.polynomial 69, [24, 23, 72], ⟨13, true, (175509/500000)⟩⟩, ⟨.polynomial 1, [15, 116, 42], ⟨38, true, (419267/1000000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (419267/1000000)⟩, ⟨13, true, (175509/500000)⟩, ⟨35, true, (128137/250000)⟩, ⟨34, true, (480561/1000000)⟩, ⟨29, true, (65087/200000)⟩, ⟨28, true, (51959/125000)⟩, ⟨12, true, (311437/1000000)⟩, ⟨25, true, (52631/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨38, true, (419267/1000000)⟩, ⟨13, true, (175509/500000)⟩, ⟨35, true, (128137/250000)⟩, ⟨34, true, (480561/1000000)⟩, ⟨29, true, (65087/200000)⟩, ⟨28, true, (51959/125000)⟩, ⟨12, true, (311437/1000000)⟩, ⟨25, true, (52631/125000)⟩, ⟨24, true, (99259/200000)⟩, ⟨137, false, (41309/125000)⟩, ⟨578, false, (75977/250000)⟩, ⟨379, true, (19757/200000)⟩, ⟨367, true, (66997/500000)⟩, ⟨137, true, (11929/62500)⟩, ⟨267, true, (171409/1000000)⟩, ⟨127, true, (223671/1000000)⟩, ⟨157, false, (7349/15625)⟩, ⟨279, true, (164943/1000000)⟩, ⟨57, false, (117219/200000)⟩, ⟨678, true, (51757/500000)⟩, ⟨168, false, (31617/62500)⟩, ⟨16, true, (50289/500000)⟩, ⟨36, true, (64313/500000)⟩, ⟨178, true, (17813/100000)⟩, ⟨578, true, (168871/1000000)⟩, ⟨157, true, (53647/200000)⟩, ⟨479, true, (212643/1000000)⟩, ⟨147, true, (255567/1000000)⟩, ⟨457, true, (14019/62500)⟩, ⟨37, false, (172381/500000)⟩, ⟨467, true, (29407/200000)⟩, ⟨568, true, (15551/50000)⟩, ⟨567, true, (5797/25000)⟩, ⟨469, true, (114413/500000)⟩, ⟨456, true, (26163/100000)⟩, ⟨369, true, (1997/12500)⟩, ⟨169, true, (94439/1000000)⟩, ⟨378, true, (134003/1000000)⟩, ⟨135, false, (602717/1000000)⟩, ⟨145, false, (253129/500000)⟩, ⟨15, true, (72319/250000)⟩, ⟨59, true, (123/1000)⟩, ⟨347, true, (108683/1000000)⟩, ⟨278, true, (98991/1000000)⟩, ⟨789, true, (150691/1000000)⟩, ⟨257, true, (80017/500000)⟩, ⟨146, true, (270949/1000000)⟩, ⟨136, true, (60907/500000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 57, 66, 69, 71, 72, 73, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 70, [22, 81, 35], ⟨39, true, (190693/500000)⟩⟩, ⟨.polynomial 71, [87, 86, 35], ⟨45, true, (44763/100000)⟩⟩, ⟨.polynomial 72, [88, 23, 48], ⟨14, true, (464527/1000000)⟩⟩, ⟨.polynomial 73, [89, 84, 36], ⟨49, true, (207413/500000)⟩⟩, ⟨.polynomial 74, [89, 87, 36], ⟨57, true, (10447/25000)⟩⟩, ⟨.polynomial 75, [90, 87, 36], ⟨58, true, (24851/50000)⟩⟩, ⟨.polynomial 80, [83, 51, 34], ⟨245, true, (238669/500000)⟩⟩, ⟨.polynomial 81, [84, 22, 34], ⟨124, true, (286119/500000)⟩⟩]
def state31 : List Endpoint := [⟨124, true, (286119/500000)⟩, ⟨245, true, (238669/500000)⟩, ⟨58, true, (24851/50000)⟩, ⟨57, true, (10447/25000)⟩, ⟨49, true, (207413/500000)⟩, ⟨14, true, (464527/1000000)⟩, ⟨45, true, (44763/100000)⟩, ⟨39, true, (190693/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 82, [85, 22, 38], ⟨246, true, (102861/250000)⟩⟩, ⟨.polynomial 83, [86, 26, 35], ⟨249, true, (235293/500000)⟩⟩, ⟨.polynomial 84, [25, 53, 33], ⟨128, true, (62599/125000)⟩⟩, ⟨.polynomial 85, [25, 54, 30], ⟨268, true, (186957/500000)⟩⟩, ⟨.polynomial 128, [55, 29, 56], ⟨289, true, (3317/8000)⟩⟩, ⟨.polynomial 86, [55, 85, 41], ⟨345, true, (425987/1000000)⟩⟩, ⟨.polynomial 129, [56, 27, 41], ⟨134, true, (277557/500000)⟩⟩, ⟨.polynomial 2, [87, 52, 39], ⟨358, true, (197937/500000)⟩⟩]
def state32 : List Endpoint := [⟨358, true, (197937/500000)⟩, ⟨134, true, (277557/500000)⟩, ⟨345, true, (425987/1000000)⟩, ⟨289, true, (3317/8000)⟩, ⟨268, true, (186957/500000)⟩, ⟨128, true, (62599/125000)⟩, ⟨249, true, (235293/500000)⟩, ⟨246, true, (102861/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 87, [29, 53, 39], ⟨138, true, (502997/1000000)⟩⟩, ⟨.polynomial 88, [29, 54, 36], ⟨368, true, (371511/1000000)⟩⟩, ⟨.polynomial 89, [26, 103, 25, 104, 76], ⟨26, true, (123641/1000000)⟩⟩, ⟨.polynomial 3, [22, 104, 21, 105, 77], ⟨36, true, (133853/1000000)⟩⟩, ⟨.polynomial 130, [17, 105, 106, 60, 78], ⟨16, true, (101599/1000000)⟩⟩, ⟨.polynomial 5, [108, 93, 23, 100, 50], ⟨235, true, (163347/1000000)⟩⟩, ⟨.polynomial 90, [109, 35, 23, 101, 51], ⟨123, true, (146173/1000000)⟩⟩, ⟨.polynomial 91, [110, 34, 22, 102, 52], ⟨239, true, (64763/500000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (64763/500000)⟩, ⟨123, true, (146173/1000000)⟩, ⟨235, true, (163347/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨36, true, (133853/1000000)⟩, ⟨26, true, (123641/1000000)⟩, ⟨368, true, (371511/1000000)⟩, ⟨138, true, (502997/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 93, [2, 98, 102, 10, 75], ⟨234, true, (51617/500000)⟩⟩, ⟨.polynomial 131, [2, 97, 104, 98, 34], ⟨235, true, (164231/1000000)⟩⟩, ⟨.polynomial 132, [99, 8, 10, 73, 76], ⟨356, true, (305403/1000000)⟩⟩, ⟨.polynomial 94, [100, 64, 99, 10, 78], ⟨137, true, (39703/200000)⟩⟩, ⟨.polynomial 95, [1, 65, 100, 10, 79], ⟨367, true, (71081/500000)⟩⟩, ⟨.polynomial 133, [36, 98, 70, 22, 87], ⟨259, true, (1773/12500)⟩⟩, ⟨.polynomial 134, [32, 99, 71, 16, 88], ⟨359, true, (145019/1000000)⟩⟩, ⟨.polynomial 135, [33, 95, 71, 0, 69], ⟨59, true, (148689/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (148689/1000000)⟩, ⟨359, true, (145019/1000000)⟩, ⟨259, true, (1773/12500)⟩, ⟨367, true, (71081/500000)⟩, ⟨137, true, (39703/200000)⟩, ⟨356, true, (305403/1000000)⟩, ⟨235, true, (164231/1000000)⟩, ⟨234, true, (51617/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 98, [18, 96, 105, 101, 71], ⟨359, true, (9913/62500)⟩⟩, ⟨.polynomial 136, [34, 101, 117, 18, 90], ⟨139, true, (55957/500000)⟩⟩, ⟨.polynomial 99, [26, 70, 109, 102, 82], ⟨129, true, (58769/500000)⟩⟩, ⟨.polynomial 137, [20, 99, 1, 106, 73], ⟨149, true, (108587/1000000)⟩⟩, ⟨.polynomial 138, [21, 72, 83, 0, 84], ⟨139, true, (12309/100000)⟩⟩, ⟨.polynomial 139, [20, 101, 0, 102, 75], ⟨189, true, (121403/1000000)⟩⟩, ⟨.polynomial 140, [85, 0, 21, 74, 58], ⟨139, true, (1924/15625)⟩⟩, ⟨.polynomial 141, [34, 76, 119, 111, 49], ⟨37, true, (53179/250000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (53179/250000)⟩, ⟨139, true, (1924/15625)⟩, ⟨189, true, (121403/1000000)⟩, ⟨139, true, (12309/100000)⟩, ⟨149, true, (108587/1000000)⟩, ⟨129, true, (58769/500000)⟩, ⟨139, true, (55957/500000)⟩, ⟨359, true, (9913/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (53179/250000)⟩, ⟨139, true, (1924/15625)⟩, ⟨189, true, (121403/1000000)⟩, ⟨149, true, (108587/1000000)⟩, ⟨129, true, (58769/500000)⟩, ⟨359, true, (9913/62500)⟩, ⟨59, true, (148689/1000000)⟩, ⟨259, true, (1773/12500)⟩, ⟨367, true, (71081/500000)⟩, ⟨137, true, (39703/200000)⟩, ⟨235, true, (164231/1000000)⟩, ⟨234, true, (51617/500000)⟩, ⟨239, true, (64763/500000)⟩, ⟨123, true, (146173/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨36, true, (133853/1000000)⟩, ⟨26, true, (123641/1000000)⟩, ⟨138, true, (502997/1000000)⟩, ⟨358, true, (197937/500000)⟩, ⟨345, true, (425987/1000000)⟩, ⟨289, true, (3317/8000)⟩, ⟨268, true, (186957/500000)⟩, ⟨128, true, (62599/125000)⟩, ⟨249, true, (235293/500000)⟩, ⟨246, true, (102861/250000)⟩, ⟨124, true, (286119/500000)⟩, ⟨245, true, (238669/500000)⟩, ⟨58, true, (24851/50000)⟩, ⟨57, true, (10447/25000)⟩, ⟨49, true, (207413/500000)⟩, ⟨14, true, (464527/1000000)⟩, ⟨45, true, (44763/100000)⟩, ⟨38, true, (419267/1000000)⟩, ⟨35, true, (128137/250000)⟩, ⟨29, true, (65087/200000)⟩, ⟨28, true, (51959/125000)⟩, ⟨12, true, (311437/1000000)⟩, ⟨25, true, (52631/125000)⟩, ⟨24, true, (99259/200000)⟩, ⟨578, false, (75977/250000)⟩, ⟨267, true, (171409/1000000)⟩, ⟨157, false, (7349/15625)⟩, ⟨57, false, (117219/200000)⟩, ⟨678, true, (51757/500000)⟩, ⟨157, true, (53647/200000)⟩, ⟨479, true, (212643/1000000)⟩, ⟨147, true, (255567/1000000)⟩, ⟨457, true, (14019/62500)⟩, ⟨37, false, (172381/500000)⟩, ⟨568, true, (15551/50000)⟩, ⟨369, true, (1997/12500)⟩, ⟨169, true, (94439/1000000)⟩, ⟨378, true, (134003/1000000)⟩, ⟨15, true, (72319/250000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 45, 46, 47, 48, 50, 54, 56, 58, 59, 65, 66, 67, 68, 69, 71, 75, 76, 77, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 100, [28, 73, 84, 47, 39], ⟨47, true, (196517/1000000)⟩⟩, ⟨.polynomial 10, [28, 74, 85, 76, 40], ⟨48, true, (90277/500000)⟩⟩, ⟨.polynomial 101, [80, 73, 19, 77, 59], ⟨148, true, (12567/100000)⟩⟩, ⟨.polynomial 102, [78, 46, 76, 52, 42], ⟨468, true, (126853/1000000)⟩⟩, ⟨.polynomial 103, [83, 33, 55, 42, 8, 93, 67], ⟨269, true, (25599/200000)⟩⟩, ⟨.polynomial 105, [30, 93, 84, 36, 29, 58, 73], ⟨146, true, (154977/500000)⟩⟩, ⟨.polynomial 106, [85, 33, 27, 59, 28, 94, 74], ⟨168, true, (291247/1000000)⟩⟩, ⟨.polynomial 142, [28, 13, 27, 95, 2, 34, 75], ⟨689, true, (14291/62500)⟩⟩]
def state36 : List Endpoint := [⟨689, true, (14291/62500)⟩, ⟨168, true, (291247/1000000)⟩, ⟨146, true, (154977/500000)⟩, ⟨269, true, (25599/200000)⟩, ⟨468, true, (126853/1000000)⟩, ⟨148, true, (12567/100000)⟩, ⟨48, true, (90277/500000)⟩, ⟨47, true, (196517/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 143, [83, 23, 26, 97, 86, 96, 66], ⟨68, true, (51471/500000)⟩⟩, ⟨.polynomial 107, [20, 93, 90, 41, 92, 7, 75], ⟨347, true, (23249/200000)⟩⟩, ⟨.polynomial 11, [20, 94, 86, 45, 93, 37, 75], ⟨257, true, (87583/500000)⟩⟩, ⟨.polynomial 19, [42, 90, 99, 36, 100, 91, 78], ⟨456, true, (34943/125000)⟩⟩, ⟨.polynomial 20, [101, 16, 97, 37, 41, 91, 79], ⟨469, true, (7407/31250)⟩⟩, ⟨.polynomial 110, [66, 34, 84, 29, 40, 92, 74], ⟨256, true, (3003/12500)⟩⟩, ⟨.polynomial 111, [89, 97, 32, 95, 92, 3, 72], ⟨278, true, (109771/1000000)⟩⟩, ⟨.polynomial 112, [53, 91, 96, 48, 14, 25, 73], ⟨27, true, (112069/500000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (112069/500000)⟩, ⟨278, true, (109771/1000000)⟩, ⟨256, true, (3003/12500)⟩, ⟨469, true, (7407/31250)⟩, ⟨456, true, (34943/125000)⟩, ⟨257, true, (87583/500000)⟩, ⟨347, true, (23249/200000)⟩, ⟨68, true, (51471/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 144, [10, 26, 95, 35, 40, 93, 76], ⟨356, true, (4822/15625)⟩⟩, ⟨.polynomial 28, [42, 93, 63, 27, 98, 94, 75], ⟨127, true, (241511/1000000)⟩⟩, ⟨.polynomial 145, [99, 23, 63, 28, 41, 94, 76], ⟨279, true, (83043/500000)⟩⟩, ⟨.polynomial 30, [62, 38, 92, 2, 15, 95, 76], ⟨467, true, (19917/125000)⟩⟩, ⟨.polynomial 114, [94, 20, 26, 10, 49, 96, 84], ⟨379, true, (109631/1000000)⟩⟩, ⟨.polynomial 115, [111, 94, 103, 20, 53, 102, 87], ⟨347, true, (14649/125000)⟩⟩, ⟨.polynomial 146, [112, 15, 104, 36, 54, 101, 88], ⟨136, true, (134277/1000000)⟩⟩, ⟨.polynomial 147, [49, 107, 54, 8, 60, 96, 92], ⟨578, true, (192299/1000000)⟩⟩]
def state38 : List Endpoint := [⟨578, true, (192299/1000000)⟩, ⟨136, true, (134277/1000000)⟩, ⟨347, true, (14649/125000)⟩, ⟨379, true, (109631/1000000)⟩, ⟨467, true, (19917/125000)⟩, ⟨279, true, (83043/500000)⟩, ⟨127, true, (241511/1000000)⟩, ⟨356, true, (4822/15625)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 117, [49, 108, 54, 9, 60, 97, 93], ⟨178, true, (48251/250000)⟩⟩, ⟨.polynomial 148, [48, 109, 54, 10, 59, 98, 94], ⟨789, true, (173283/1000000)⟩⟩, ⟨.polynomial 36, [10, 25, 107], ⟨24, true, (102731/200000)⟩⟩, ⟨.polynomial 37, [43, 115, 13], ⟨25, true, (456881/1000000)⟩⟩, ⟨.polynomial 118, [44, 42, 107], ⟨12, true, (1989/6250)⟩⟩, ⟨.polynomial 38, [13, 113, 14], ⟨28, true, (426909/1000000)⟩⟩, ⟨.polynomial 39, [30, 29, 8], ⟨34, true, (21057/40000)⟩⟩, ⟨.polynomial 119, [46, 119, 14], ⟨35, true, (535461/1000000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (535461/1000000)⟩, ⟨34, true, (21057/40000)⟩, ⟨28, true, (426909/1000000)⟩, ⟨12, true, (1989/6250)⟩, ⟨25, true, (456881/1000000)⟩, ⟨24, true, (102731/200000)⟩, ⟨789, true, (173283/1000000)⟩, ⟨178, true, (48251/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 149, [80, 74, 108], ⟨35, false, (837857/1000000)⟩⟩, ⟨.polynomial 40, [48, 118, 83], ⟨39, true, (386613/1000000)⟩⟩, ⟨.polynomial 41, [34, 118, 86], ⟨38, true, (439719/1000000)⟩⟩, ⟨.polynomial 42, [124, 123, 23], ⟨45, true, (58193/125000)⟩⟩, ⟨.polynomial 43, [125, 50, 30], ⟨14, true, (504553/1000000)⟩⟩, ⟨.polynomial 44, [126, 122, 24], ⟨49, true, (26439/62500)⟩⟩, ⟨.polynomial 46, [126, 29, 87], ⟨58, true, (253481/500000)⟩⟩, ⟨.polynomial 121, [81, 123, 78], ⟨58, false, (797003/1000000)⟩⟩]
def state40 : List Endpoint := [⟨58, false, (797003/1000000)⟩, ⟨58, true, (253481/500000)⟩, ⟨49, true, (26439/62500)⟩, ⟨14, true, (504553/1000000)⟩, ⟨45, true, (58193/125000)⟩, ⟨38, true, (439719/1000000)⟩, ⟨39, true, (386613/1000000)⟩, ⟨35, false, (837857/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨58, false, (797003/1000000)⟩, ⟨58, true, (253481/500000)⟩, ⟨49, true, (26439/62500)⟩, ⟨14, true, (504553/1000000)⟩, ⟨45, true, (58193/125000)⟩, ⟨38, true, (439719/1000000)⟩, ⟨39, true, (386613/1000000)⟩, ⟨35, false, (837857/1000000)⟩, ⟨35, true, (535461/1000000)⟩, ⟨34, true, (21057/40000)⟩, ⟨28, true, (426909/1000000)⟩, ⟨12, true, (1989/6250)⟩, ⟨25, true, (456881/1000000)⟩, ⟨24, true, (102731/200000)⟩, ⟨789, true, (173283/1000000)⟩, ⟨178, true, (48251/250000)⟩, ⟨578, true, (192299/1000000)⟩, ⟨136, true, (134277/1000000)⟩, ⟨347, true, (14649/125000)⟩, ⟨379, true, (109631/1000000)⟩, ⟨467, true, (19917/125000)⟩, ⟨279, true, (83043/500000)⟩, ⟨127, true, (241511/1000000)⟩, ⟨27, true, (112069/500000)⟩, ⟨278, true, (109771/1000000)⟩, ⟨256, true, (3003/12500)⟩, ⟨456, true, (34943/125000)⟩, ⟨257, true, (87583/500000)⟩, ⟨68, true, (51471/500000)⟩, ⟨689, true, (14291/62500)⟩, ⟨168, true, (291247/1000000)⟩, ⟨146, true, (154977/500000)⟩, ⟨269, true, (25599/200000)⟩, ⟨468, true, (126853/1000000)⟩, ⟨148, true, (12567/100000)⟩, ⟨47, true, (196517/1000000)⟩, ⟨37, true, (53179/250000)⟩, ⟨139, true, (1924/15625)⟩, ⟨189, true, (121403/1000000)⟩, ⟨149, true, (108587/1000000)⟩, ⟨359, true, (9913/62500)⟩, ⟨59, true, (148689/1000000)⟩, ⟨259, true, (1773/12500)⟩, ⟨367, true, (71081/500000)⟩, ⟨137, true, (39703/200000)⟩, ⟨235, true, (164231/1000000)⟩, ⟨239, true, (64763/500000)⟩, ⟨123, true, (146173/1000000)⟩, ⟨16, true, (101599/1000000)⟩, ⟨36, true, (133853/1000000)⟩, ⟨26, true, (123641/1000000)⟩, ⟨57, true, (10447/25000)⟩, ⟨578, false, (75977/250000)⟩, ⟨267, true, (171409/1000000)⟩, ⟨157, false, (7349/15625)⟩, ⟨57, false, (117219/200000)⟩, ⟨678, true, (51757/500000)⟩, ⟨157, true, (53647/200000)⟩, ⟨479, true, (212643/1000000)⟩, ⟨147, true, (255567/1000000)⟩, ⟨457, true, (14019/62500)⟩, ⟨378, true, (134003/1000000)⟩, ⟨146, false, (533363/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [48, 28, 30], ⟨18, true, (123947/250000)⟩⟩, ⟨.polynomial 49, [29, 94, 30], ⟨89, true, (212299/500000)⟩⟩, ⟨.polynomial 50, [91, 29, 62], ⟨245, true, (49247/100000)⟩⟩, ⟨.polynomial 51, [92, 56, 23], ⟨246, true, (84749/200000)⟩⟩, ⟨.polynomial 52, [93, 25, 62], ⟨249, true, (471729/1000000)⟩⟩, ⟨.polynomial 53, [32, 29, 21], ⟨258, true, (119309/250000)⟩⟩, ⟨.polynomial 54, [28, 30, 21], ⟨128, true, (272143/500000)⟩⟩, ⟨.polynomial 55, [60, 31, 63], ⟨268, true, (192347/500000)⟩⟩]
def state41 : List Endpoint := [⟨268, true, (192347/500000)⟩, ⟨128, true, (272143/500000)⟩, ⟨258, true, (119309/250000)⟩, ⟨249, true, (471729/1000000)⟩, ⟨246, true, (84749/200000)⟩, ⟨245, true, (49247/100000)⟩, ⟨89, true, (212299/500000)⟩, ⟨18, true, (123947/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 56, [32, 29, 22], ⟨289, true, (22457/50000)⟩⟩, ⟨.polynomial 57, [27, 93, 69], ⟨345, true, (6789/15625)⟩⟩, ⟨.polynomial 122, [28, 54, 69], ⟨134, true, (285637/500000)⟩⟩, ⟨.polynomial 58, [29, 30, 69], ⟨349, true, (219733/500000)⟩⟩, ⟨.polynomial 60, [56, 73, 27], ⟨138, true, (262761/500000)⟩⟩, ⟨.polynomial 123, [56, 74, 69], ⟨368, true, (379679/1000000)⟩⟩, ⟨.polynomial 124, [75, 33, 28], ⟨389, true, (416917/1000000)⟩⟩, ⟨.polynomial 150, [69, 67, 30], ⟨158, false, (14531/25000)⟩⟩]
def state42 : List Endpoint := [⟨158, false, (14531/25000)⟩, ⟨389, true, (416917/1000000)⟩, ⟨368, true, (379679/1000000)⟩, ⟨138, true, (262761/500000)⟩, ⟨349, true, (219733/500000)⟩, ⟨134, true, (285637/500000)⟩, ⟨345, true, (6789/15625)⟩, ⟨289, true, (22457/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 151, [42, 78], ⟨145, true, (133797/1000000)⟩⟩, ⟨.polynomial 62, [28], ⟨15, true, (1989/6250)⟩⟩, ⟨.polynomial 125, [7], ⟨145, false, (214363/500000)⟩⟩, ⟨.polynomial 126, [9], ⟨135, false, (8836/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [97, 109, 55, 43, 25, 110, 106], ⟨378, true, (139731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [96, 108, 69, 71, 29, 66, 106], ⟨356, true, (321823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [97, 109, 70, 72, 28, 68, 59], ⟨369, true, (18117/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [98, 110, 71, 73, 27, 20, 6], ⟨456, true, (289063/1000000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (289063/1000000)⟩, ⟨369, true, (18117/100000)⟩, ⟨356, true, (321823/1000000)⟩, ⟨378, true, (139731/1000000)⟩, ⟨135, false, (8836/15625)⟩, ⟨145, false, (214363/500000)⟩, ⟨15, true, (1989/6250)⟩, ⟨145, true, (133797/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [99, 111, 72, 74, 26, 19, 63], ⟨469, true, (130593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [100, 112, 73, 75, 76, 52, 82], ⟨567, true, (253797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [101, 113, 74, 76, 27, 20, 105], ⟨568, true, (169401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [102, 114, 75, 77, 25, 18, 65], ⟨689, true, (26329/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [102, 52, 120, 51, 125, 24, 61], ⟨467, true, (20147/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 7, 125, 78, 124, 66, 107], ⟨169, true, (19269/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,3, true⟩, [103, 9, 122, 66, 103], ⟨37, false, (169517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [104, 10, 123, 67, 35, 21, 114], ⟨457, true, (23959/100000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (23959/100000)⟩, ⟨37, false, (169517/500000)⟩, ⟨169, true, (19269/200000)⟩, ⟨467, true, (20147/125000)⟩, ⟨689, true, (26329/100000)⟩, ⟨568, true, (169401/500000)⟩, ⟨567, true, (253797/1000000)⟩, ⟨469, true, (130593/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨457, true, (23959/100000)⟩, ⟨37, false, (169517/500000)⟩, ⟨169, true, (19269/200000)⟩, ⟨467, true, (20147/125000)⟩, ⟨689, true, (26329/100000)⟩, ⟨568, true, (169401/500000)⟩, ⟨567, true, (253797/1000000)⟩, ⟨469, true, (130593/500000)⟩, ⟨456, true, (289063/1000000)⟩, ⟨369, true, (18117/100000)⟩, ⟨356, true, (321823/1000000)⟩, ⟨378, true, (139731/1000000)⟩, ⟨135, false, (8836/15625)⟩, ⟨145, false, (214363/500000)⟩, ⟨15, true, (1989/6250)⟩, ⟨145, true, (133797/1000000)⟩, ⟨158, false, (14531/25000)⟩, ⟨389, true, (416917/1000000)⟩, ⟨368, true, (379679/1000000)⟩, ⟨138, true, (262761/500000)⟩, ⟨349, true, (219733/500000)⟩, ⟨134, true, (285637/500000)⟩, ⟨289, true, (22457/50000)⟩, ⟨268, true, (192347/500000)⟩, ⟨128, true, (272143/500000)⟩, ⟨18, true, (123947/250000)⟩, ⟨58, false, (797003/1000000)⟩, ⟨49, true, (26439/62500)⟩, ⟨14, true, (504553/1000000)⟩, ⟨38, true, (439719/1000000)⟩, ⟨35, true, (535461/1000000)⟩, ⟨34, true, (21057/40000)⟩, ⟨28, true, (426909/1000000)⟩, ⟨25, true, (456881/1000000)⟩, ⟨24, true, (102731/200000)⟩, ⟨789, true, (173283/1000000)⟩, ⟨578, true, (192299/1000000)⟩, ⟨136, true, (134277/1000000)⟩, ⟨347, true, (14649/125000)⟩, ⟨127, true, (241511/1000000)⟩, ⟨278, true, (109771/1000000)⟩, ⟨256, true, (3003/12500)⟩, ⟨257, true, (87583/500000)⟩, ⟨68, true, (51471/500000)⟩, ⟨168, true, (291247/1000000)⟩, ⟨146, true, (154977/500000)⟩, ⟨269, true, (25599/200000)⟩, ⟨148, true, (12567/100000)⟩, ⟨47, true, (196517/1000000)⟩, ⟨37, true, (53179/250000)⟩, ⟨139, true, (1924/15625)⟩, ⟨149, true, (108587/1000000)⟩, ⟨359, true, (9913/62500)⟩, ⟨59, true, (148689/1000000)⟩, ⟨259, true, (1773/12500)⟩, ⟨235, true, (164231/1000000)⟩, ⟨239, true, (64763/500000)⟩, ⟨123, true, (146173/1000000)⟩, ⟨57, false, (117219/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 31, 32, 34, 35, 37, 40, 41, 42, 44, 45, 46, 48, 49, 50, 54, 56, 57, 59, 60, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 77, 78, 79, 87, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [69, 11, 88, 49, 28, 21, 47], ⟨147, true, (145371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [70, 12, 89, 50, 28, 21, 77], ⟨479, true, (230007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [71, 13, 90, 51, 16, 83, 77], ⟨157, true, (276063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 1,8, true⟩, [72, 14, 91, 52, 28, 22], ⟨178, true, (206641/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [72, 12, 96, 97, 38, 37], ⟨26, true, (130811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [73, 13, 97, 98, 36, 35], ⟨36, true, (143123/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [74, 14, 98, 99, 34, 20], ⟨16, true, (55449/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [75, 15, 99, 100, 74, 22], ⟨146, false, (66497/125000)⟩⟩]
def state45 : List Endpoint := [⟨146, false, (66497/125000)⟩, ⟨16, true, (55449/500000)⟩, ⟨36, true, (143123/1000000)⟩, ⟨26, true, (130811/1000000)⟩, ⟨178, true, (206641/1000000)⟩, ⟨157, true, (276063/1000000)⟩, ⟨479, true, (230007/1000000)⟩, ⟨147, true, (145371/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [75, 53, 1, 101, 96, 85, 4], ⟨678, true, (21407/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [67, 15, 99, 101, 103, 64, 96], ⟨236, true, (52151/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [36, 15, 53, 102, 79, 71], ⟨368, false, (499771/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,5, false⟩, [75, 10, 50, 96, 83, 79, 25], ⟨57, false, (291511/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,2, false⟩, [73, 48, 23, 92, 106, 45, 44], ⟨27, true, (247261/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, false⟩, [74, 49, 24, 93, 43, 42], ⟨37, true, (108977/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [75, 50, 25, 94, 71, 98, 38], ⟨127, true, (251893/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [76, 51, 26, 95, 5, 56, 38], ⟨267, true, (47299/250000)⟩⟩]
def state46 : List Endpoint := [⟨267, true, (47299/250000)⟩, ⟨127, true, (251893/1000000)⟩, ⟨37, true, (108977/500000)⟩, ⟨27, true, (247261/1000000)⟩, ⟨57, false, (291511/500000)⟩, ⟨368, false, (499771/1000000)⟩, ⟨236, true, (52151/500000)⟩, ⟨678, true, (21407/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [77, 52, 27, 96, 72, 70, 38], ⟨279, true, (188753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, true⟩, [78, 53, 28, 97, 98, 36], ⟨137, true, (10359/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,6, true⟩, [79, 54, 29, 98, 28, 36], ⟨367, true, (151209/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,9, true⟩, [80, 55, 30, 99, 71, 36], ⟨379, true, (4591/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, true⟩, [81, 56, 31, 100, 32, 36], ⟨157, false, (105641/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,8, false⟩, [82, 57, 32, 101, 82], ⟨578, false, (14909/50000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,1, false⟩, [11, 13, 33, 3, 59, 82], ⟨137, false, (62353/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,9, false⟩, [12, 14, 34, 4, 32, 82], ⟨379, false, (149327/500000)⟩⟩]
def state47 : List Endpoint := [⟨379, false, (149327/500000)⟩, ⟨137, false, (62353/200000)⟩, ⟨578, false, (14909/50000)⟩, ⟨157, false, (105641/250000)⟩, ⟨379, true, (4591/40000)⟩, ⟨367, true, (151209/1000000)⟩, ⟨137, true, (10359/50000)⟩, ⟨279, true, (188753/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [11, 72, 109], ⟨24, true, (268389/500000)⟩⟩, ⟨.polynomial 65, [20, 117, 66], ⟨25, true, (464051/1000000)⟩⟩, ⟨.polynomial 0, [21, 19, 109], ⟨12, true, (334709/1000000)⟩⟩, ⟨.polynomial 66, [14, 115, 67], ⟨28, true, (28127/62500)⟩⟩, ⟨.polynomial 127, [23, 117, 74], ⟨29, true, (175903/500000)⟩⟩, ⟨.polynomial 67, [15, 77, 67], ⟨34, true, (531663/1000000)⟩⟩, ⟨.polynomial 68, [24, 122, 40], ⟨35, true, (278973/500000)⟩⟩, ⟨.polynomial 69, [25, 24, 68], ⟨13, true, (194149/500000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (194149/500000)⟩, ⟨35, true, (278973/500000)⟩, ⟨34, true, (531663/1000000)⟩, ⟨29, true, (175903/500000)⟩, ⟨28, true, (28127/62500)⟩, ⟨12, true, (334709/1000000)⟩, ⟨25, true, (464051/1000000)⟩, ⟨24, true, (268389/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨13, true, (194149/500000)⟩, ⟨35, true, (278973/500000)⟩, ⟨34, true, (531663/1000000)⟩, ⟨29, true, (175903/500000)⟩, ⟨28, true, (28127/62500)⟩, ⟨12, true, (334709/1000000)⟩, ⟨25, true, (464051/1000000)⟩, ⟨24, true, (268389/500000)⟩, ⟨379, false, (149327/500000)⟩, ⟨137, false, (62353/200000)⟩, ⟨578, false, (14909/50000)⟩, ⟨157, false, (105641/250000)⟩, ⟨379, true, (4591/40000)⟩, ⟨137, true, (10359/50000)⟩, ⟨279, true, (188753/1000000)⟩, ⟨267, true, (47299/250000)⟩, ⟨127, true, (251893/1000000)⟩, ⟨37, true, (108977/500000)⟩, ⟨57, false, (291511/500000)⟩, ⟨678, true, (21407/200000)⟩, ⟨146, false, (66497/125000)⟩, ⟨16, true, (55449/500000)⟩, ⟨36, true, (143123/1000000)⟩, ⟨178, true, (206641/1000000)⟩, ⟨157, true, (276063/1000000)⟩, ⟨479, true, (230007/1000000)⟩, ⟨147, true, (145371/500000)⟩, ⟨457, true, (23959/100000)⟩, ⟨37, false, (169517/500000)⟩, ⟨169, true, (19269/200000)⟩, ⟨467, true, (20147/125000)⟩, ⟨689, true, (26329/100000)⟩, ⟨568, true, (169401/500000)⟩, ⟨567, true, (253797/1000000)⟩, ⟨469, true, (130593/500000)⟩, ⟨456, true, (289063/1000000)⟩, ⟨369, true, (18117/100000)⟩, ⟨378, true, (139731/1000000)⟩, ⟨135, false, (8836/15625)⟩, ⟨145, false, (214363/500000)⟩, ⟨15, true, (1989/6250)⟩, ⟨145, true, (133797/1000000)⟩, ⟨789, true, (173283/1000000)⟩, ⟨578, true, (192299/1000000)⟩, ⟨136, true, (134277/1000000)⟩, ⟨347, true, (14649/125000)⟩, ⟨278, true, (109771/1000000)⟩, ⟨257, true, (87583/500000)⟩, ⟨68, true, (51471/500000)⟩, ⟨168, true, (291247/1000000)⟩, ⟨146, true, (154977/500000)⟩, ⟨139, true, (1924/15625)⟩, ⟨149, true, (108587/1000000)⟩, ⟨359, true, (9913/62500)⟩, ⟨59, true, (148689/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 67, 68, 69, 70, 72, 74, 75, 76, 77, 82, 83, 84, 85, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [17, 83, 37], ⟨38, true, (90137/200000)⟩⟩, ⟨.polynomial 70, [23, 85, 37], ⟨39, true, (417293/1000000)⟩⟩, ⟨.polynomial 71, [90, 89, 37], ⟨45, true, (475063/1000000)⟩⟩, ⟨.polynomial 72, [91, 24, 53], ⟨14, true, (128463/250000)⟩⟩, ⟨.polynomial 73, [92, 88, 38], ⟨49, true, (223593/500000)⟩⟩, ⟨.polynomial 74, [92, 90, 38], ⟨57, true, (439797/1000000)⟩⟩, ⟨.polynomial 75, [93, 54, 38], ⟨58, true, (66843/125000)⟩⟩, ⟨.polynomial 77, [28, 55, 56], ⟨18, true, (505087/1000000)⟩⟩]
def state49 : List Endpoint := [⟨18, true, (505087/1000000)⟩, ⟨58, true, (66843/125000)⟩, ⟨57, true, (439797/1000000)⟩, ⟨49, true, (223593/500000)⟩, ⟨14, true, (128463/250000)⟩, ⟨45, true, (475063/1000000)⟩, ⟨39, true, (417293/1000000)⟩, ⟨38, true, (90137/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [56, 92, 39], ⟨89, true, (14351/31250)⟩⟩, ⟨.polynomial 80, [89, 56, 36], ⟨245, true, (126939/250000)⟩⟩, ⟨.polynomial 81, [90, 26, 36], ⟨124, true, (127127/200000)⟩⟩, ⟨.polynomial 82, [91, 26, 41], ⟨246, true, (110843/250000)⟩⟩, ⟨.polynomial 83, [92, 26, 37], ⟨249, true, (6397/12500)⟩⟩, ⟨.polynomial 84, [29, 59, 36], ⟨128, true, (113661/200000)⟩⟩, ⟨.polynomial 85, [29, 60, 33], ⟨268, true, (203001/500000)⟩⟩, ⟨.polynomial 86, [60, 91, 42], ⟨345, true, (224891/500000)⟩⟩]
def state50 : List Endpoint := [⟨345, true, (224891/500000)⟩, ⟨268, true, (203001/500000)⟩, ⟨128, true, (113661/200000)⟩, ⟨249, true, (6397/12500)⟩, ⟨246, true, (110843/250000)⟩, ⟨124, true, (127127/200000)⟩, ⟨245, true, (126939/250000)⟩, ⟨89, true, (14351/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 129, [61, 29, 42], ⟨134, true, (307557/500000)⟩⟩, ⟨.polynomial 152, [62, 29, 42], ⟨349, true, (230987/500000)⟩⟩, ⟨.polynomial 2, [94, 55, 61], ⟨358, true, (42503/100000)⟩⟩, ⟨.polynomial 87, [32, 56, 42], ⟨138, true, (34597/62500)⟩⟩, ⟨.polynomial 153, [57, 32, 62], ⟨389, true, (427789/1000000)⟩⟩, ⟨.polynomial 89, [28, 108, 27, 109, 85], ⟨26, true, (67447/500000)⟩⟩, ⟨.polynomial 3, [24, 109, 23, 110, 86], ⟨36, true, (7343/50000)⟩⟩, ⟨.polynomial 130, [19, 110, 111, 63, 87], ⟨16, true, (112151/1000000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (112151/1000000)⟩, ⟨36, true, (7343/50000)⟩, ⟨26, true, (67447/500000)⟩, ⟨389, true, (427789/1000000)⟩, ⟨138, true, (34597/62500)⟩, ⟨358, true, (42503/100000)⟩, ⟨349, true, (230987/500000)⟩, ⟨134, true, (307557/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 5, [113, 100, 25, 106, 52], ⟨235, true, (558/3125)⟩⟩, ⟨.polynomial 90, [114, 38, 25, 107, 53], ⟨123, true, (10209/62500)⟩⟩, ⟨.polynomial 91, [115, 38, 24, 108, 54], ⟨239, true, (2919/20000)⟩⟩, ⟨.polynomial 93, [2, 105, 108, 11, 84], ⟨234, true, (110067/1000000)⟩⟩, ⟨.polynomial 131, [2, 104, 110, 105, 37], ⟨235, true, (22401/125000)⟩⟩, ⟨.polynomial 94, [106, 66, 105, 9, 86], ⟨137, true, (21209/100000)⟩⟩, ⟨.polynomial 154, [68, 85, 11, 81, 10], ⟨359, false, (38147/62500)⟩⟩, ⟨.polynomial 155, [107, 10, 84, 68, 88], ⟨379, true, (2917/25000)⟩⟩]
def state52 : List Endpoint := [⟨379, true, (2917/25000)⟩, ⟨359, false, (38147/62500)⟩, ⟨137, true, (21209/100000)⟩, ⟨235, true, (22401/125000)⟩, ⟨234, true, (110067/1000000)⟩, ⟨239, true, (2919/20000)⟩, ⟨123, true, (10209/62500)⟩, ⟨235, true, (558/3125)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 156, [38, 73, 72, 22, 96], ⟨125, true, (324169/1000000)⟩⟩, ⟨.polynomial 134, [34, 107, 87, 17, 97], ⟨359, true, (1377/8000)⟩⟩, ⟨.polynomial 135, [35, 104, 74, 0, 72], ⟨59, true, (188621/1000000)⟩⟩, ⟨.polynomial 157, [29, 109, 0, 62, 99], ⟨579, true, (31193/250000)⟩⟩, ⟨.polynomial 158, [76, 0, 30, 106, 47], ⟨59, true, (4769/25000)⟩⟩, ⟨.polynomial 97, [27, 107, 4, 111, 76], ⟨259, true, (90231/500000)⟩⟩, ⟨.polynomial 98, [22, 108, 115, 112, 77], ⟨359, true, (48113/250000)⟩⟩, ⟨.polynomial 98, [23, 109, 116, 113, 8], ⟨145, true, (135183/1000000)⟩⟩]
def state53 : List Endpoint := [⟨145, true, (135183/1000000)⟩, ⟨359, true, (48113/250000)⟩, ⟨259, true, (90231/500000)⟩, ⟨59, true, (4769/25000)⟩, ⟨579, true, (31193/250000)⟩, ⟨59, true, (188621/1000000)⟩, ⟨359, true, (1377/8000)⟩, ⟨125, true, (324169/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨145, true, (135183/1000000)⟩, ⟨359, true, (48113/250000)⟩, ⟨259, true, (90231/500000)⟩, ⟨59, true, (4769/25000)⟩, ⟨379, true, (2917/25000)⟩, ⟨137, true, (21209/100000)⟩, ⟨235, true, (22401/125000)⟩, ⟨234, true, (110067/1000000)⟩, ⟨239, true, (2919/20000)⟩, ⟨123, true, (10209/62500)⟩, ⟨16, true, (112151/1000000)⟩, ⟨36, true, (7343/50000)⟩, ⟨26, true, (67447/500000)⟩, ⟨138, true, (34597/62500)⟩, ⟨358, true, (42503/100000)⟩, ⟨349, true, (230987/500000)⟩, ⟨134, true, (307557/500000)⟩, ⟨345, true, (224891/500000)⟩, ⟨268, true, (203001/500000)⟩, ⟨128, true, (113661/200000)⟩, ⟨249, true, (6397/12500)⟩, ⟨246, true, (110843/250000)⟩, ⟨124, true, (127127/200000)⟩, ⟨245, true, (126939/250000)⟩, ⟨89, true, (14351/31250)⟩, ⟨18, true, (505087/1000000)⟩, ⟨58, true, (66843/125000)⟩, ⟨57, true, (439797/1000000)⟩, ⟨49, true, (223593/500000)⟩, ⟨14, true, (128463/250000)⟩, ⟨45, true, (475063/1000000)⟩, ⟨39, true, (417293/1000000)⟩, ⟨38, true, (90137/200000)⟩, ⟨13, true, (194149/500000)⟩, ⟨35, true, (278973/500000)⟩, ⟨34, true, (531663/1000000)⟩, ⟨29, true, (175903/500000)⟩, ⟨28, true, (28127/62500)⟩, ⟨12, true, (334709/1000000)⟩, ⟨25, true, (464051/1000000)⟩, ⟨24, true, (268389/500000)⟩, ⟨379, false, (149327/500000)⟩, ⟨578, false, (14909/50000)⟩, ⟨157, false, (105641/250000)⟩, ⟨267, true, (47299/250000)⟩, ⟨57, false, (291511/500000)⟩, ⟨678, true, (21407/200000)⟩, ⟨146, false, (66497/125000)⟩, ⟨157, true, (276063/1000000)⟩, ⟨479, true, (230007/1000000)⟩, ⟨147, true, (145371/500000)⟩, ⟨457, true, (23959/100000)⟩, ⟨37, false, (169517/500000)⟩, ⟨169, true, (19269/200000)⟩, ⟨568, true, (169401/500000)⟩, ⟨378, true, (139731/1000000)⟩, ⟨135, false, (8836/15625)⟩, ⟨15, true, (1989/6250)⟩, ⟨136, true, (134277/1000000)⟩, ⟨149, true, (108587/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55, 58, 59, 60, 64, 65, 66, 67, 68, 69, 72, 77, 78, 80, 84, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 159, [38, 76, 57, 19, 66], ⟨125, true, (335497/1000000)⟩⟩, ⟨.polynomial 136, [34, 60, 92, 17, 69], ⟨139, true, (131967/1000000)⟩⟩, ⟨.polynomial 99, [24, 55, 86, 61, 49], ⟨129, true, (134101/1000000)⟩⟩, ⟨.polynomial 137, [19, 78, 1, 3, 59], ⟨149, true, (26541/200000)⟩⟩, ⟨.polynomial 138, [20, 57, 62, 0, 51], ⟨139, true, (72449/500000)⟩⟩, ⟨.polynomial 139, [18, 80, 0, 81, 61], ⟨189, true, (72987/500000)⟩⟩, ⟨.polynomial 141, [33, 61, 94, 87, 48], ⟨37, true, (2351/10000)⟩⟩, ⟨.polynomial 100, [34, 85, 95, 58, 49], ⟨47, true, (42379/200000)⟩⟩]
def state54 : List Endpoint := [⟨47, true, (42379/200000)⟩, ⟨37, true, (2351/10000)⟩, ⟨189, true, (72987/500000)⟩, ⟨139, true, (72449/500000)⟩, ⟨149, true, (26541/200000)⟩, ⟨129, true, (134101/1000000)⟩, ⟨139, true, (131967/1000000)⟩, ⟨125, true, (335497/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 10, [34, 86, 96, 88, 50], ⟨48, true, (48947/250000)⟩⟩, ⟨.polynomial 101, [92, 85, 22, 89, 71], ⟨148, true, (67263/500000)⟩⟩, ⟨.polynomial 102, [90, 56, 88, 64, 52], ⟨468, true, (139053/1000000)⟩⟩, ⟨.polynomial 103, [95, 39, 64, 51, 8, 104, 79], ⟨269, true, (70237/500000)⟩⟩, ⟨.polynomial 105, [34, 104, 96, 42, 33, 69, 85], ⟨146, true, (354193/1000000)⟩⟩, ⟨.polynomial 160, [34, 16, 1, 43, 33, 105, 86], ⟨469, true, (72067/250000)⟩⟩, ⟨.polynomial 106, [98, 40, 32, 71, 33, 106, 87], ⟨168, true, (335927/1000000)⟩⟩, ⟨.polynomial 143, [95, 26, 29, 108, 98, 107, 78], ⟨68, true, (13739/125000)⟩⟩]
def state55 : List Endpoint := [⟨68, true, (13739/125000)⟩, ⟨168, true, (335927/1000000)⟩, ⟨469, true, (72067/250000)⟩, ⟨146, true, (354193/1000000)⟩, ⟨269, true, (70237/500000)⟩, ⟨468, true, (139053/1000000)⟩, ⟨148, true, (67263/500000)⟩, ⟨48, true, (48947/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 107, [23, 104, 101, 48, 103, 7, 87], ⟨347, true, (125089/1000000)⟩⟩, ⟨.polynomial 11, [23, 105, 98, 54, 104, 43, 87], ⟨257, true, (189327/1000000)⟩⟩, ⟨.polynomial 12, [27, 106, 23, 55, 105, 43, 88], ⟨127, true, (275657/1000000)⟩⟩, ⟨.polynomial 108, [106, 43, 23, 56, 27, 107, 89], ⟨279, true, (190273/1000000)⟩⟩, ⟨.polynomial 19, [50, 104, 112, 42, 113, 19, 92], ⟨456, true, (310323/1000000)⟩⟩, ⟨.polynomial 110, [78, 39, 97, 33, 47, 105, 87], ⟨256, true, (17253/62500)⟩⟩, ⟨.polynomial 111, [102, 109, 36, 107, 105, 4, 85], ⟨278, true, (29233/250000)⟩⟩, ⟨.polynomial 112, [63, 104, 108, 57, 15, 29, 86], ⟨27, true, (49693/200000)⟩⟩]
def state56 : List Endpoint := [⟨27, true, (49693/200000)⟩, ⟨278, true, (29233/250000)⟩, ⟨256, true, (17253/62500)⟩, ⟨456, true, (310323/1000000)⟩, ⟨279, true, (190273/1000000)⟩, ⟨127, true, (275657/1000000)⟩, ⟨257, true, (189327/1000000)⟩, ⟨347, true, (125089/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 144, [11, 30, 108, 41, 45, 106, 89], ⟨356, true, (10669/31250)⟩⟩, ⟨.polynomial 30, [71, 42, 103, 0, 14, 106, 87], ⟨467, true, (174841/1000000)⟩⟩, ⟨.polynomial 114, [105, 19, 29, 9, 54, 107, 95], ⟨379, true, (63271/500000)⟩⟩, ⟨.polynomial 161, [14, 114, 111, 10, 48, 32, 92], ⟨367, true, (158139/1000000)⟩⟩, ⟨.polynomial 162, [103, 11, 24, 109, 107, 33, 69], ⟨145, true, (1829/12500)⟩⟩, ⟨.polynomial 163, [16, 37, 113, 44, 50, 24, 94], ⟨369, true, (45323/250000)⟩⟩, ⟨.polynomial 164, [65, 105, 45, 87, 61, 1, 86], ⟨49, true, (56923/125000)⟩⟩, ⟨.polynomial 146, [125, 16, 117, 41, 63, 115, 102], ⟨136, true, (37151/250000)⟩⟩]
def state57 : List Endpoint := [⟨136, true, (37151/250000)⟩, ⟨49, true, (56923/125000)⟩, ⟨369, true, (45323/250000)⟩, ⟨145, true, (1829/12500)⟩, ⟨367, true, (158139/1000000)⟩, ⟨379, true, (63271/500000)⟩, ⟨467, true, (174841/1000000)⟩, ⟨356, true, (10669/31250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨136, true, (37151/250000)⟩, ⟨49, true, (56923/125000)⟩, ⟨369, true, (45323/250000)⟩, ⟨367, true, (158139/1000000)⟩, ⟨379, true, (63271/500000)⟩, ⟨467, true, (174841/1000000)⟩, ⟨356, true, (10669/31250)⟩, ⟨27, true, (49693/200000)⟩, ⟨278, true, (29233/250000)⟩, ⟨256, true, (17253/62500)⟩, ⟨456, true, (310323/1000000)⟩, ⟨279, true, (190273/1000000)⟩, ⟨127, true, (275657/1000000)⟩, ⟨257, true, (189327/1000000)⟩, ⟨347, true, (125089/1000000)⟩, ⟨68, true, (13739/125000)⟩, ⟨168, true, (335927/1000000)⟩, ⟨469, true, (72067/250000)⟩, ⟨146, true, (354193/1000000)⟩, ⟨269, true, (70237/500000)⟩, ⟨148, true, (67263/500000)⟩, ⟨48, true, (48947/250000)⟩, ⟨47, true, (42379/200000)⟩, ⟨37, true, (2351/10000)⟩, ⟨189, true, (72987/500000)⟩, ⟨139, true, (72449/500000)⟩, ⟨149, true, (26541/200000)⟩, ⟨359, true, (48113/250000)⟩, ⟨259, true, (90231/500000)⟩, ⟨59, true, (4769/25000)⟩, ⟨137, true, (21209/100000)⟩, ⟨235, true, (22401/125000)⟩, ⟨234, true, (110067/1000000)⟩, ⟨239, true, (2919/20000)⟩, ⟨123, true, (10209/62500)⟩, ⟨16, true, (112151/1000000)⟩, ⟨36, true, (7343/50000)⟩, ⟨26, true, (67447/500000)⟩, ⟨249, true, (6397/12500)⟩, ⟨124, true, (127127/200000)⟩, ⟨245, true, (126939/250000)⟩, ⟨57, true, (439797/1000000)⟩, ⟨14, true, (128463/250000)⟩, ⟨45, true, (475063/1000000)⟩, ⟨29, true, (175903/500000)⟩, ⟨12, true, (334709/1000000)⟩, ⟨25, true, (464051/1000000)⟩, ⟨578, false, (14909/50000)⟩, ⟨157, false, (105641/250000)⟩, ⟨267, true, (47299/250000)⟩, ⟨57, false, (291511/500000)⟩, ⟨678, true, (21407/200000)⟩, ⟨146, false, (66497/125000)⟩, ⟨157, true, (276063/1000000)⟩, ⟨479, true, (230007/1000000)⟩, ⟨147, true, (145371/500000)⟩, ⟨457, true, (23959/100000)⟩, ⟨37, false, (169517/500000)⟩, ⟨568, true, (169401/500000)⟩, ⟨378, true, (139731/1000000)⟩, ⟨15, true, (1989/6250)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 52, 54, 55, 59, 61, 62, 68, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 147, [40, 88, 43, 8, 46, 78, 74], ⟨578, true, (21149/100000)⟩⟩, ⟨.polynomial 117, [40, 89, 43, 9, 46, 79, 75], ⟨178, true, (108933/500000)⟩⟩, ⟨.polynomial 148, [40, 90, 3, 10, 46, 80, 76], ⟨789, true, (96783/500000)⟩⟩, ⟨.polynomial 36, [10, 25, 88], ⟨24, true, (6917/12500)⟩⟩, ⟨.polynomial 165, [50, 76, 64], ⟨125, true, (87221/250000)⟩⟩, ⟨.polynomial 37, [42, 97, 14], ⟨25, true, (251971/500000)⟩⟩, ⟨.polynomial 118, [43, 41, 90], ⟨12, true, (68009/200000)⟩⟩, ⟨.polynomial 38, [14, 95, 15], ⟨28, true, (458397/1000000)⟩⟩]
def state58 : List Endpoint := [⟨28, true, (458397/1000000)⟩, ⟨12, true, (68009/200000)⟩, ⟨25, true, (251971/500000)⟩, ⟨125, true, (87221/250000)⟩, ⟨24, true, (6917/12500)⟩, ⟨789, true, (96783/500000)⟩, ⟨178, true, (108933/500000)⟩, ⟨578, true, (21149/100000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [31, 30, 22], ⟨34, true, (143021/250000)⟩⟩, ⟨.polynomial 119, [45, 101, 15], ⟨35, true, (145317/250000)⟩⟩, ⟨.polynomial 149, [67, 60, 91], ⟨35, false, (12954/15625)⟩⟩, ⟨.polynomial 40, [47, 100, 13], ⟨39, true, (13161/31250)⟩⟩, ⟨.polynomial 41, [35, 100, 71], ⟨38, true, (467831/1000000)⟩⟩, ⟨.polynomial 42, [106, 105, 23], ⟨45, true, (496323/1000000)⟩⟩, ⟨.polynomial 43, [107, 49, 32], ⟨14, true, (34959/62500)⟩⟩, ⟨.polynomial 44, [108, 104, 32], ⟨49, true, (118567/250000)⟩⟩]
def state59 : List Endpoint := [⟨49, true, (118567/250000)⟩, ⟨14, true, (34959/62500)⟩, ⟨45, true, (496323/1000000)⟩, ⟨38, true, (467831/1000000)⟩, ⟨39, true, (13161/31250)⟩, ⟨35, false, (12954/15625)⟩, ⟨35, true, (145317/250000)⟩, ⟨34, true, (143021/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [108, 31, 74], ⟨58, true, (270857/500000)⟩⟩, ⟨.polynomial 121, [67, 105, 64], ⟨58, false, (394101/500000)⟩⟩, ⟨.polynomial 47, [53, 33, 34], ⟨18, true, (55799/100000)⟩⟩, ⟨.polynomial 50, [104, 32, 75], ⟨245, true, (521917/1000000)⟩⟩, ⟨.polynomial 53, [33, 28, 19], ⟨258, true, (517749/1000000)⟩⟩, ⟨.polynomial 54, [33, 29, 19], ⟨128, true, (122091/200000)⟩⟩, ⟨.polynomial 55, [71, 30, 73], ⟨268, true, (413163/1000000)⟩⟩, ⟨.polynomial 56, [31, 34, 20], ⟨289, true, (500771/1000000)⟩⟩]
def state60 : List Endpoint := [⟨289, true, (500771/1000000)⟩, ⟨268, true, (413163/1000000)⟩, ⟨128, true, (122091/200000)⟩, ⟨258, true, (517749/1000000)⟩, ⟨245, true, (521917/1000000)⟩, ⟨18, true, (55799/100000)⟩, ⟨58, false, (394101/500000)⟩, ⟨58, true, (270857/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 57, [38, 105, 80], ⟨345, true, (457679/1000000)⟩⟩, ⟨.polynomial 122, [39, 55, 80], ⟨134, true, (627921/1000000)⟩⟩, ⟨.polynomial 58, [40, 30, 80], ⟨349, true, (240819/500000)⟩⟩, ⟨.polynomial 60, [57, 86, 25], ⟨138, true, (569687/1000000)⟩⟩, ⟨.polynomial 123, [31, 87, 79], ⟨368, true, (80981/200000)⟩⟩, ⟨.polynomial 124, [88, 33, 26], ⟨389, true, (459839/1000000)⟩⟩, ⟨.polynomial 150, [78, 77, 28], ⟨158, false, (251439/500000)⟩⟩, ⟨.polynomial 151, [41, 83], ⟨145, true, (2979/20000)⟩⟩]
def state61 : List Endpoint := [⟨145, true, (2979/20000)⟩, ⟨158, false, (251439/500000)⟩, ⟨389, true, (459839/1000000)⟩, ⟨368, true, (80981/200000)⟩, ⟨138, true, (569687/1000000)⟩, ⟨349, true, (240819/500000)⟩, ⟨134, true, (627921/1000000)⟩, ⟨345, true, (457679/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨145, true, (2979/20000)⟩, ⟨158, false, (251439/500000)⟩, ⟨389, true, (459839/1000000)⟩, ⟨368, true, (80981/200000)⟩, ⟨138, true, (569687/1000000)⟩, ⟨349, true, (240819/500000)⟩, ⟨134, true, (627921/1000000)⟩, ⟨345, true, (457679/1000000)⟩, ⟨289, true, (500771/1000000)⟩, ⟨268, true, (413163/1000000)⟩, ⟨128, true, (122091/200000)⟩, ⟨258, true, (517749/1000000)⟩, ⟨245, true, (521917/1000000)⟩, ⟨18, true, (55799/100000)⟩, ⟨58, false, (394101/500000)⟩, ⟨58, true, (270857/500000)⟩, ⟨49, true, (118567/250000)⟩, ⟨14, true, (34959/62500)⟩, ⟨45, true, (496323/1000000)⟩, ⟨38, true, (467831/1000000)⟩, ⟨39, true, (13161/31250)⟩, ⟨35, false, (12954/15625)⟩, ⟨35, true, (145317/250000)⟩, ⟨34, true, (143021/250000)⟩, ⟨28, true, (458397/1000000)⟩, ⟨12, true, (68009/200000)⟩, ⟨25, true, (251971/500000)⟩, ⟨125, true, (87221/250000)⟩, ⟨24, true, (6917/12500)⟩, ⟨578, true, (21149/100000)⟩, ⟨136, true, (37151/250000)⟩, ⟨467, true, (174841/1000000)⟩, ⟨27, true, (49693/200000)⟩, ⟨278, true, (29233/250000)⟩, ⟨256, true, (17253/62500)⟩, ⟨127, true, (275657/1000000)⟩, ⟨257, true, (189327/1000000)⟩, ⟨347, true, (125089/1000000)⟩, ⟨68, true, (13739/125000)⟩, ⟨168, true, (335927/1000000)⟩, ⟨146, true, (354193/1000000)⟩, ⟨269, true, (70237/500000)⟩, ⟨148, true, (67263/500000)⟩, ⟨48, true, (48947/250000)⟩, ⟨47, true, (42379/200000)⟩, ⟨37, true, (2351/10000)⟩, ⟨189, true, (72987/500000)⟩, ⟨139, true, (72449/500000)⟩, ⟨149, true, (26541/200000)⟩, ⟨359, true, (48113/250000)⟩, ⟨259, true, (90231/500000)⟩, ⟨59, true, (4769/25000)⟩, ⟨235, true, (22401/125000)⟩, ⟨234, true, (110067/1000000)⟩, ⟨239, true, (2919/20000)⟩, ⟨123, true, (10209/62500)⟩, ⟨26, true, (67447/500000)⟩, ⟨57, true, (439797/1000000)⟩, ⟨157, true, (276063/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 37, 39, 40, 41, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 73, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [25], ⟨15, true, (68009/200000)⟩⟩, ⟨.polynomial 126, [8], ⟨135, false, (542321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [74, 85, 46, 34, 21, 86, 83], ⟨378, true, (897/6250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [74, 37, 93, 59, 28, 2], ⟨16, true, (11231/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [74, 86, 0, 60, 26, 56, 84], ⟨356, true, (345847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [75, 87, 1, 61, 25, 59, 52], ⟨369, true, (6389/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [76, 88, 2, 62, 24, 18, 6], ⟨456, true, (320137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [77, 89, 3, 63, 64, 43, 65], ⟨567, true, (67517/250000)⟩⟩]
def state62 : List Endpoint := [⟨567, true, (67517/250000)⟩, ⟨456, true, (320137/1000000)⟩, ⟨369, true, (6389/31250)⟩, ⟨356, true, (345847/1000000)⟩, ⟨16, true, (11231/100000)⟩, ⟨378, true, (897/6250)⟩, ⟨135, false, (542321/1000000)⟩, ⟨15, true, (68009/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [78, 90, 4, 64, 23, 19, 82], ⟨568, true, (363253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [77, 6, 95, 54, 27, 16, 87], ⟨457, true, (50711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [78, 7, 96, 55, 27, 16, 52], ⟨147, true, (321413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [79, 8, 97, 56, 27, 16, 86], ⟨479, true, (62979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [80, 9, 98, 57, 11, 92, 86], ⟨157, true, (17639/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 1,8, true⟩, [81, 10, 99, 58, 26, 17], ⟨178, true, (58181/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [81, 7, 104, 105, 42, 40], ⟨26, true, (28501/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 8, 105, 106, 38, 37], ⟨36, true, (155451/1000000)⟩⟩]
def state63 : List Endpoint := [⟨36, true, (155451/1000000)⟩, ⟨26, true, (28501/200000)⟩, ⟨178, true, (58181/250000)⟩, ⟨157, true, (17639/62500)⟩, ⟨479, true, (62979/250000)⟩, ⟨147, true, (321413/1000000)⟩, ⟨457, true, (50711/200000)⟩, ⟨568, true, (363253/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [83, 9, 106, 107, 33, 15], ⟨16, true, (121221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [84, 10, 107, 108, 109, 70, 69], ⟨236, true, (106919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [85, 11, 108, 109, 84, 18], ⟨146, false, (529933/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [85, 59, 2, 110, 105, 95, 5], ⟨678, true, (110257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [34, 11, 58, 110, 88, 81], ⟨368, false, (249303/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [35, 12, 59, 111, 110, 94, 67], ⟨169, true, (397/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [86, 11, 57, 105, 106, 103, 26], ⟨378, true, (71789/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,2, false⟩, [84, 52, 0, 102, 115, 49, 47], ⟨27, true, (13407/50000)⟩⟩]
def state64 : List Endpoint := [⟨27, true, (13407/50000)⟩, ⟨378, true, (71789/500000)⟩, ⟨169, true, (397/4000)⟩, ⟨368, false, (249303/500000)⟩, ⟨678, true, (110257/1000000)⟩, ⟨146, false, (529933/1000000)⟩, ⟨236, true, (106919/1000000)⟩, ⟨16, true, (121221/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,3, false⟩, [85, 53, 1, 103, 46, 43], ⟨37, true, (119573/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [86, 54, 2, 104, 80, 52, 35], ⟨127, true, (291841/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [87, 55, 3, 105, 8, 60, 35], ⟨267, true, (103151/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [88, 56, 4, 106, 81, 77, 35], ⟨279, true, (217437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, true⟩, [89, 57, 5, 107, 108, 32], ⟨137, true, (109043/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,6, true⟩, [90, 58, 6, 108, 24, 32], ⟨367, true, (164457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,9, true⟩, [91, 59, 7, 109, 79, 32], ⟨379, true, (33149/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, true⟩, [92, 60, 8, 110, 29, 32], ⟨157, false, (97187/250000)⟩⟩]
def state65 : List Endpoint := [⟨157, false, (97187/250000)⟩, ⟨379, true, (33149/250000)⟩, ⟨367, true, (164457/1000000)⟩, ⟨137, true, (109043/500000)⟩, ⟨279, true, (217437/1000000)⟩, ⟨267, true, (103151/500000)⟩, ⟨127, true, (291841/1000000)⟩, ⟨37, true, (119573/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨157, false, (97187/250000)⟩, ⟨379, true, (33149/250000)⟩, ⟨367, true, (164457/1000000)⟩, ⟨137, true, (109043/500000)⟩, ⟨279, true, (217437/1000000)⟩, ⟨267, true, (103151/500000)⟩, ⟨127, true, (291841/1000000)⟩, ⟨37, true, (119573/500000)⟩, ⟨27, true, (13407/50000)⟩, ⟨378, true, (71789/500000)⟩, ⟨169, true, (397/4000)⟩, ⟨368, false, (249303/500000)⟩, ⟨678, true, (110257/1000000)⟩, ⟨146, false, (529933/1000000)⟩, ⟨236, true, (106919/1000000)⟩, ⟨16, true, (121221/1000000)⟩, ⟨36, true, (155451/1000000)⟩, ⟨26, true, (28501/200000)⟩, ⟨178, true, (58181/250000)⟩, ⟨157, true, (17639/62500)⟩, ⟨479, true, (62979/250000)⟩, ⟨147, true, (321413/1000000)⟩, ⟨457, true, (50711/200000)⟩, ⟨568, true, (363253/1000000)⟩, ⟨567, true, (67517/250000)⟩, ⟨456, true, (320137/1000000)⟩, ⟨369, true, (6389/31250)⟩, ⟨356, true, (345847/1000000)⟩, ⟨135, false, (542321/1000000)⟩, ⟨15, true, (68009/200000)⟩, ⟨58, false, (394101/500000)⟩, ⟨35, false, (12954/15625)⟩, ⟨578, true, (21149/100000)⟩, ⟨136, true, (37151/250000)⟩, ⟨467, true, (174841/1000000)⟩, ⟨278, true, (29233/250000)⟩, ⟨256, true, (17253/62500)⟩, ⟨257, true, (189327/1000000)⟩, ⟨347, true, (125089/1000000)⟩, ⟨68, true, (13739/125000)⟩, ⟨168, true, (335927/1000000)⟩, ⟨146, true, (354193/1000000)⟩, ⟨269, true, (70237/500000)⟩, ⟨48, true, (48947/250000)⟩, ⟨47, true, (42379/200000)⟩, ⟨139, true, (72449/500000)⟩, ⟨149, true, (26541/200000)⟩, ⟨59, true, (4769/25000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 46, 53, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 79, 80, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,8, false⟩, [50, 32, 9, 67, 50], ⟨578, false, (294333/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,5, false⟩, [50, 19, 10, 4, 32, 30, 31], ⟨57, false, (572873/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,1, false⟩, [13, 14, 11, 4, 35, 51], ⟨137, false, (295937/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,9, false⟩, [14, 15, 12, 5, 29, 51], ⟨379, false, (17491/62500)⟩⟩, ⟨.polynomial 64, [12, 48, 75], ⟨24, true, (114607/200000)⟩⟩, ⟨.polynomial 65, [22, 83, 41], ⟨25, true, (511553/1000000)⟩⟩, ⟨.polynomial 0, [23, 21, 76], ⟨12, true, (178363/500000)⟩⟩, ⟨.polynomial 66, [15, 81, 42], ⟨28, true, (59759/125000)⟩⟩]
def state66 : List Endpoint := [⟨28, true, (59759/125000)⟩, ⟨12, true, (178363/500000)⟩, ⟨25, true, (511553/1000000)⟩, ⟨24, true, (114607/200000)⟩, ⟨379, false, (17491/62500)⟩, ⟨137, false, (295937/1000000)⟩, ⟨57, false, (572873/1000000)⟩, ⟨578, false, (294333/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 127, [25, 83, 50], ⟨29, true, (375979/1000000)⟩⟩, ⟨.polynomial 67, [16, 53, 47], ⟨34, true, (57613/100000)⟩⟩, ⟨.polynomial 68, [26, 88, 37], ⟨35, true, (297149/500000)⟩⟩, ⟨.polynomial 69, [27, 26, 44], ⟨13, true, (106319/250000)⟩⟩, ⟨.polynomial 1, [19, 86, 21], ⟨38, true, (118931/250000)⟩⟩, ⟨.polynomial 1, [70, 87, 22], ⟨37, false, (335187/1000000)⟩⟩, ⟨.polynomial 70, [30, 89, 40], ⟨39, true, (452899/1000000)⟩⟩, ⟨.polynomial 71, [94, 93, 40], ⟨45, true, (506137/1000000)⟩⟩]
def state67 : List Endpoint := [⟨45, true, (506137/1000000)⟩, ⟨39, true, (452899/1000000)⟩, ⟨37, false, (335187/1000000)⟩, ⟨38, true, (118931/250000)⟩, ⟨13, true, (106319/250000)⟩, ⟨35, true, (297149/500000)⟩, ⟨34, true, (57613/100000)⟩, ⟨29, true, (375979/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [95, 31, 57], ⟨14, true, (284207/500000)⟩⟩, ⟨.polynomial 74, [95, 93, 41], ⟨57, true, (114017/250000)⟩⟩, ⟨.polynomial 75, [96, 57, 41], ⟨58, true, (113233/200000)⟩⟩, ⟨.polynomial 77, [34, 58, 59], ⟨18, true, (28353/50000)⟩⟩, ⟨.polynomial 80, [91, 57, 42], ⟨245, true, (267941/500000)⟩⟩, ⟨.polynomial 81, [92, 27, 42], ⟨124, true, (353127/500000)⟩⟩, ⟨.polynomial 82, [93, 27, 56], ⟨246, true, (474143/1000000)⟩⟩, ⟨.polynomial 83, [94, 27, 43], ⟨249, true, (562353/1000000)⟩⟩]
def state68 : List Endpoint := [⟨249, true, (562353/1000000)⟩, ⟨246, true, (474143/1000000)⟩, ⟨124, true, (353127/500000)⟩, ⟨245, true, (267941/500000)⟩, ⟨18, true, (28353/50000)⟩, ⟨58, true, (113233/200000)⟩, ⟨57, true, (114017/250000)⟩, ⟨14, true, (284207/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 84, [30, 59, 42], ⟨128, true, (641497/1000000)⟩⟩, ⟨.polynomial 85, [30, 60, 37], ⟨268, true, (433491/1000000)⟩⟩, ⟨.polynomial 86, [64, 93, 48], ⟨345, true, (117911/250000)⟩⟩, ⟨.polynomial 129, [65, 30, 48], ⟨134, true, (166147/250000)⟩⟩, ⟨.polynomial 152, [66, 29, 48], ⟨349, true, (509601/1000000)⟩⟩, ⟨.polynomial 2, [96, 38, 61], ⟨358, true, (112017/250000)⟩⟩, ⟨.polynomial 87, [33, 39, 48], ⟨138, true, (148597/250000)⟩⟩, ⟨.polynomial 88, [33, 40, 43], ⟨368, true, (104573/250000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (104573/250000)⟩, ⟨138, true, (148597/250000)⟩, ⟨358, true, (112017/250000)⟩, ⟨349, true, (509601/1000000)⟩, ⟨134, true, (166147/250000)⟩, ⟨345, true, (117911/250000)⟩, ⟨268, true, (433491/1000000)⟩, ⟨128, true, (641497/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 89, [27, 110, 26, 111, 88], ⟨26, true, (146183/1000000)⟩⟩, ⟨.polynomial 3, [23, 111, 22, 112, 89], ⟨36, true, (157753/1000000)⟩⟩, ⟨.polynomial 130, [17, 112, 113, 63, 90], ⟨16, true, (30611/250000)⟩⟩, ⟨.polynomial 5, [115, 102, 24, 108, 21], ⟨235, true, (38139/200000)⟩⟩, ⟨.polynomial 90, [116, 39, 24, 109, 22], ⟨123, true, (35701/200000)⟩⟩, ⟨.polynomial 91, [117, 38, 22, 110, 23], ⟨239, true, (162449/1000000)⟩⟩, ⟨.polynomial 93, [2, 107, 110, 11, 88], ⟨234, true, (58011/500000)⟩⟩, ⟨.polynomial 131, [2, 106, 112, 107, 36], ⟨235, true, (193557/1000000)⟩⟩]
def state70 : List Endpoint := [⟨235, true, (193557/1000000)⟩, ⟨234, true, (58011/500000)⟩, ⟨239, true, (162449/1000000)⟩, ⟨123, true, (35701/200000)⟩, ⟨235, true, (38139/200000)⟩, ⟨16, true, (30611/250000)⟩, ⟨36, true, (157753/1000000)⟩, ⟨26, true, (146183/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨235, true, (193557/1000000)⟩, ⟨234, true, (58011/500000)⟩, ⟨239, true, (162449/1000000)⟩, ⟨123, true, (35701/200000)⟩, ⟨16, true, (30611/250000)⟩, ⟨36, true, (157753/1000000)⟩, ⟨26, true, (146183/1000000)⟩, ⟨368, true, (104573/250000)⟩, ⟨138, true, (148597/250000)⟩, ⟨358, true, (112017/250000)⟩, ⟨349, true, (509601/1000000)⟩, ⟨134, true, (166147/250000)⟩, ⟨345, true, (117911/250000)⟩, ⟨268, true, (433491/1000000)⟩, ⟨128, true, (641497/1000000)⟩, ⟨249, true, (562353/1000000)⟩, ⟨246, true, (474143/1000000)⟩, ⟨124, true, (353127/500000)⟩, ⟨245, true, (267941/500000)⟩, ⟨18, true, (28353/50000)⟩, ⟨58, true, (113233/200000)⟩, ⟨57, true, (114017/250000)⟩, ⟨14, true, (284207/500000)⟩, ⟨45, true, (506137/1000000)⟩, ⟨37, false, (335187/1000000)⟩, ⟨38, true, (118931/250000)⟩, ⟨13, true, (106319/250000)⟩, ⟨35, true, (297149/500000)⟩, ⟨29, true, (375979/1000000)⟩, ⟨28, true, (59759/125000)⟩, ⟨12, true, (178363/500000)⟩, ⟨24, true, (114607/200000)⟩, ⟨379, false, (17491/62500)⟩, ⟨57, false, (572873/1000000)⟩, ⟨578, false, (294333/1000000)⟩, ⟨157, false, (97187/250000)⟩, ⟨267, true, (103151/500000)⟩, ⟨378, true, (71789/500000)⟩, ⟨169, true, (397/4000)⟩, ⟨678, true, (110257/1000000)⟩, ⟨146, false, (529933/1000000)⟩, ⟨236, true, (106919/1000000)⟩, ⟨157, true, (17639/62500)⟩, ⟨457, true, (50711/200000)⟩, ⟨568, true, (363253/1000000)⟩, ⟨135, false, (542321/1000000)⟩, ⟨15, true, (68009/200000)⟩, ⟨136, true, (37151/250000)⟩, ⟨48, true, (48947/250000)⟩, ⟨139, true, (72449/500000)⟩, ⟨149, true, (26541/200000)⟩, ⟨59, true, (4769/25000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 35, 36, 38, 39, 40, 45, 49, 50, 52, 53, 54, 59, 62, 63, 68, 69, 73, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 94, [72, 37, 71, 8, 54], ⟨137, true, (222413/1000000)⟩⟩, ⟨.polynomial 154, [46, 53, 10, 50, 9], ⟨359, false, (52033/100000)⟩⟩, ⟨.polynomial 166, [62, 47, 48, 14, 29], ⟨145, false, (359789/1000000)⟩⟩, ⟨.polynomial 134, [30, 72, 54, 15, 63], ⟨359, true, (210493/1000000)⟩⟩, ⟨.polynomial 135, [31, 70, 50, 0, 49], ⟨59, true, (29237/125000)⟩⟩, ⟨.polynomial 157, [26, 74, 0, 48, 65], ⟨579, true, (7371/50000)⟩⟩, ⟨.polynomial 158, [52, 0, 27, 72, 41], ⟨59, true, (47611/200000)⟩⟩, ⟨.polynomial 98, [19, 73, 79, 76, 4], ⟨359, true, (117489/500000)⟩⟩]
def state71 : List Endpoint := [⟨359, true, (117489/500000)⟩, ⟨59, true, (47611/200000)⟩, ⟨579, true, (7371/50000)⟩, ⟨59, true, (29237/125000)⟩, ⟨359, true, (210493/1000000)⟩, ⟨145, false, (359789/1000000)⟩, ⟨359, false, (52033/100000)⟩, ⟨137, true, (222413/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 98, [20, 74, 80, 77, 6], ⟨145, true, (162479/1000000)⟩⟩, ⟨.polynomial 167, [39, 0, 55, 26, 68], ⟨125, true, (197957/500000)⟩⟩, ⟨.polynomial 168, [40, 60, 90, 27, 69], ⟨129, true, (9381/62500)⟩⟩, ⟨.polynomial 169, [70, 56, 37, 2, 22], ⟨15, false, (255243/500000)⟩⟩, ⟨.polynomial 7, [38, 78, 92, 84, 0], ⟨139, true, (39291/250000)⟩⟩, ⟨.polynomial 170, [70, 58, 16, 4, 24], ⟨125, false, (671601/1000000)⟩⟩, ⟨.polynomial 171, [31, 80, 3, 5, 0], ⟨149, true, (13411/100000)⟩⟩, ⟨.polynomial 99, [32, 53, 89, 0, 55], ⟨129, true, (4869/31250)⟩⟩]
def state72 : List Endpoint := [⟨129, true, (4869/31250)⟩, ⟨149, true, (13411/100000)⟩, ⟨125, false, (671601/1000000)⟩, ⟨139, true, (39291/250000)⟩, ⟨15, false, (255243/500000)⟩, ⟨129, true, (9381/62500)⟩, ⟨125, true, (197957/500000)⟩, ⟨145, true, (162479/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 137, [27, 82, 3, 7, 61], ⟨149, true, (161053/1000000)⟩⟩, ⟨.polynomial 138, [28, 55, 64, 0, 57], ⟨139, true, (169631/1000000)⟩⟩, ⟨.polynomial 141, [39, 55, 96, 89, 42], ⟨578, true, (221161/1000000)⟩⟩, ⟨.polynomial 100, [40, 87, 97, 62, 53], ⟨47, true, (112109/500000)⟩⟩, ⟨.polynomial 172, [49, 93, 68, 96, 81], ⟨248, true, (54803/500000)⟩⟩, ⟨.polynomial 173, [40, 58, 99, 29, 82], ⟨178, true, (59769/250000)⟩⟩, ⟨.polynomial 10, [42, 90, 100, 92, 56], ⟨48, true, (8331/40000)⟩⟩, ⟨.polynomial 174, [93, 1, 91, 90, 57], ⟨148, true, (14329/100000)⟩⟩]
def state73 : List Endpoint := [⟨148, true, (14329/100000)⟩, ⟨48, true, (8331/40000)⟩, ⟨178, true, (59769/250000)⟩, ⟨248, true, (54803/500000)⟩, ⟨47, true, (112109/500000)⟩, ⟨578, true, (221161/1000000)⟩, ⟨139, true, (169631/1000000)⟩, ⟨149, true, (161053/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 102, [94, 63, 92, 68, 58], ⟨468, true, (74807/500000)⟩⟩, ⟨.polynomial 104, [28, 106, 99, 52, 66, 71, 89], ⟨136, true, (39213/250000)⟩⟩, ⟨.polynomial 105, [43, 107, 100, 49, 42, 72, 90], ⟨146, true, (15883/40000)⟩⟩, ⟨.polynomial 105, [44, 108, 101, 50, 43, 73, 67], ⟨25, true, (517013/1000000)⟩⟩, ⟨.polynomial 106, [102, 48, 41, 74, 42, 109, 92], ⟨168, true, (94101/250000)⟩⟩, ⟨.polynomial 143, [99, 34, 38, 111, 102, 110, 84], ⟨68, true, (115521/1000000)⟩⟩, ⟨.polynomial 175, [96, 35, 12, 111, 22, 34, 75], ⟨69, true, (54597/500000)⟩⟩, ⟨.polynomial 107, [32, 109, 106, 56, 108, 8, 93], ⟨347, true, (66139/500000)⟩⟩]
def state74 : List Endpoint := [⟨347, true, (66139/500000)⟩, ⟨69, true, (54597/500000)⟩, ⟨68, true, (115521/1000000)⟩, ⟨168, true, (94101/250000)⟩, ⟨25, true, (517013/1000000)⟩, ⟨146, true, (15883/40000)⟩, ⟨136, true, (39213/250000)⟩, ⟨468, true, (74807/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 11, [32, 110, 103, 61, 109, 52, 93], ⟨257, true, (50333/250000)⟩⟩, ⟨.polynomial 12, [36, 111, 32, 62, 110, 52, 94], ⟨127, true, (76809/250000)⟩⟩, ⟨.polynomial 176, [52, 112, 1, 11, 109, 54, 96], ⟨457, true, (256767/1000000)⟩⟩, ⟨.polynomial 13, [52, 113, 1, 12, 110, 54, 97], ⟨147, true, (3243/10000)⟩⟩, ⟨.polynomial 19, [59, 110, 117, 53, 118, 26, 99], ⟨456, true, (86277/250000)⟩⟩, ⟨.polynomial 177, [60, 111, 28, 43, 83, 53, 96], ⟨256, true, (12327/40000)⟩⟩, ⟨.polynomial 178, [69, 110, 60, 38, 68, 50, 95], ⟨35, true, (603453/1000000)⟩⟩, ⟨.polynomial 112, [70, 110, 114, 0, 19, 39, 94], ⟨27, true, (135813/500000)⟩⟩]
def state75 : List Endpoint := [⟨27, true, (135813/500000)⟩, ⟨35, true, (603453/1000000)⟩, ⟨256, true, (12327/40000)⟩, ⟨456, true, (86277/250000)⟩, ⟨147, true, (3243/10000)⟩, ⟨457, true, (256767/1000000)⟩, ⟨127, true, (76809/250000)⟩, ⟨257, true, (50333/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨27, true, (135813/500000)⟩, ⟨35, true, (603453/1000000)⟩, ⟨256, true, (12327/40000)⟩, ⟨456, true, (86277/250000)⟩, ⟨147, true, (3243/10000)⟩, ⟨457, true, (256767/1000000)⟩, ⟨127, true, (76809/250000)⟩, ⟨257, true, (50333/250000)⟩, ⟨347, true, (66139/500000)⟩, ⟨69, true, (54597/500000)⟩, ⟨68, true, (115521/1000000)⟩, ⟨168, true, (94101/250000)⟩, ⟨25, true, (517013/1000000)⟩, ⟨146, true, (15883/40000)⟩, ⟨136, true, (39213/250000)⟩, ⟨468, true, (74807/500000)⟩, ⟨148, true, (14329/100000)⟩, ⟨48, true, (8331/40000)⟩, ⟨248, true, (54803/500000)⟩, ⟨578, true, (221161/1000000)⟩, ⟨139, true, (169631/1000000)⟩, ⟨149, true, (161053/1000000)⟩, ⟨129, true, (4869/31250)⟩, ⟨125, true, (197957/500000)⟩, ⟨359, true, (117489/500000)⟩, ⟨59, true, (47611/200000)⟩, ⟨137, true, (222413/1000000)⟩, ⟨235, true, (193557/1000000)⟩, ⟨234, true, (58011/500000)⟩, ⟨239, true, (162449/1000000)⟩, ⟨123, true, (35701/200000)⟩, ⟨16, true, (30611/250000)⟩, ⟨36, true, (157753/1000000)⟩, ⟨26, true, (146183/1000000)⟩, ⟨368, true, (104573/250000)⟩, ⟨358, true, (112017/250000)⟩, ⟨349, true, (509601/1000000)⟩, ⟨134, true, (166147/250000)⟩, ⟨345, true, (117911/250000)⟩, ⟨268, true, (433491/1000000)⟩, ⟨249, true, (562353/1000000)⟩, ⟨246, true, (474143/1000000)⟩, ⟨124, true, (353127/500000)⟩, ⟨245, true, (267941/500000)⟩, ⟨14, true, (284207/500000)⟩, ⟨45, true, (506137/1000000)⟩, ⟨37, false, (335187/1000000)⟩, ⟨38, true, (118931/250000)⟩, ⟨13, true, (106319/250000)⟩, ⟨29, true, (375979/1000000)⟩, ⟨12, true, (178363/500000)⟩, ⟨24, true, (114607/200000)⟩, ⟨379, false, (17491/62500)⟩, ⟨57, false, (572873/1000000)⟩, ⟨578, false, (294333/1000000)⟩, ⟨267, true, (103151/500000)⟩, ⟨378, true, (71789/500000)⟩, ⟨678, true, (110257/1000000)⟩, ⟨157, true, (17639/62500)⟩, ⟨135, false, (542321/1000000)⟩, ⟨15, true, (68009/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 30, 32, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 76, 77, 79, 82, 85, 86, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 27, [76, 1, 86, 38, 17, 79, 63], ⟨47, true, (224809/1000000)⟩⟩, ⟨.polynomial 144, [14, 28, 83, 39, 42, 81, 67], ⟨356, true, (23397/62500)⟩⟩, ⟨.polynomial 179, [85, 37, 78, 29, 20, 81, 66], ⟨278, true, (24837/200000)⟩⟩, ⟨.polynomial 30, [60, 41, 79, 1, 18, 82, 66], ⟨467, true, (47433/250000)⟩⟩, ⟨.polynomial 180, [49, 24, 81, 52, 29, 41, 63], ⟨49, true, (261483/500000)⟩⟩, ⟨.polynomial 181, [56, 31, 49, 90, 55, 13, 71], ⟨37, true, (64889/250000)⟩⟩, ⟨.polynomial 114, [83, 0, 31, 14, 1, 85, 74], ⟨379, true, (151107/1000000)⟩⟩, ⟨.polynomial 161, [20, 92, 89, 15, 48, 33, 73], ⟨367, true, (176481/1000000)⟩⟩]
def state76 : List Endpoint := [⟨367, true, (176481/1000000)⟩, ⟨379, true, (151107/1000000)⟩, ⟨37, true, (64889/250000)⟩, ⟨49, true, (261483/500000)⟩, ⟨467, true, (47433/250000)⟩, ⟨278, true, (24837/200000)⟩, ⟨356, true, (23397/62500)⟩, ⟨47, true, (224809/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 162, [82, 16, 29, 87, 85, 34, 60], ⟨145, true, (42847/250000)⟩⟩, ⟨.polynomial 163, [22, 38, 91, 45, 50, 29, 75], ⟨369, true, (219427/1000000)⟩⟩, ⟨.polynomial 182, [11, 31, 70, 46, 58, 87, 69], ⟨49, true, (35729/62500)⟩⟩, ⟨.polynomial 116, [25, 30, 22, 90, 45, 69, 73], ⟨567, true, (272097/1000000)⟩⟩, ⟨.polynomial 146, [103, 23, 96, 43, 59, 94, 82], ⟨136, true, (161139/1000000)⟩⟩, ⟨.polynomial 183, [56, 24, 4, 52, 36, 28, 79], ⟨568, true, (15299/40000)⟩⟩, ⟨.polynomial 147, [57, 100, 59, 11, 26, 90, 87], ⟨578, true, (46601/200000)⟩⟩, ⟨.polynomial 117, [57, 101, 59, 12, 65, 91, 88], ⟨178, true, (245573/1000000)⟩⟩]
def state77 : List Endpoint := [⟨178, true, (245573/1000000)⟩, ⟨578, true, (46601/200000)⟩, ⟨568, true, (15299/40000)⟩, ⟨136, true, (161139/1000000)⟩, ⟨567, true, (272097/1000000)⟩, ⟨49, true, (35729/62500)⟩, ⟨369, true, (219427/1000000)⟩, ⟨145, true, (42847/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 148, [56, 102, 5, 13, 65, 92, 89], ⟨789, true, (229357/1000000)⟩⟩, ⟨.polynomial 184, [68, 88, 83], ⟨14, false, (368433/500000)⟩⟩, ⟨.polynomial 36, [18, 17, 101], ⟨24, true, (117887/200000)⟩⟩, ⟨.polynomial 165, [31, 90, 79], ⟨125, true, (423651/1000000)⟩⟩, ⟨.polynomial 37, [53, 109, 22], ⟨25, true, (273679/500000)⟩⟩, ⟨.polynomial 118, [54, 52, 103], ⟨12, true, (361627/1000000)⟩⟩, ⟨.polynomial 118, [93, 55, 104], ⟨16, false, (12139/62500)⟩⟩, ⟨.polynomial 38, [93, 109, 20], ⟨27, false, (1079/3125)⟩⟩]
def state78 : List Endpoint := [⟨27, false, (1079/3125)⟩, ⟨16, false, (12139/62500)⟩, ⟨12, true, (361627/1000000)⟩, ⟨25, true, (273679/500000)⟩, ⟨125, true, (423651/1000000)⟩, ⟨24, true, (117887/200000)⟩, ⟨14, false, (368433/500000)⟩, ⟨789, true, (229357/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 38, [24, 110, 21], ⟨28, true, (488811/1000000)⟩⟩, ⟨.polynomial 39, [19, 24, 33], ⟨34, true, (616643/1000000)⟩⟩, ⟨.polynomial 119, [58, 115, 24], ⟨35, true, (125021/200000)⟩⟩, ⟨.polynomial 149, [73, 80, 106], ⟨35, false, (40753/50000)⟩⟩, ⟨.polynomial 40, [60, 37, 18], ⟨39, true, (243187/500000)⟩⟩, ⟨.polynomial 41, [23, 115, 85], ⟨38, true, (248067/500000)⟩⟩, ⟨.polynomial 42, [120, 119, 33], ⟨45, true, (132777/250000)⟩⟩, ⟨.polynomial 43, [121, 62, 44], ⟨14, true, (612519/1000000)⟩⟩]
def state79 : List Endpoint := [⟨14, true, (612519/1000000)⟩, ⟨45, true, (132777/250000)⟩, ⟨38, true, (248067/500000)⟩, ⟨39, true, (243187/500000)⟩, ⟨35, false, (40753/50000)⟩, ⟨35, true, (125021/200000)⟩, ⟨34, true, (616643/1000000)⟩, ⟨28, true, (488811/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨14, true, (612519/1000000)⟩, ⟨45, true, (132777/250000)⟩, ⟨38, true, (248067/500000)⟩, ⟨39, true, (243187/500000)⟩, ⟨35, false, (40753/50000)⟩, ⟨35, true, (125021/200000)⟩, ⟨34, true, (616643/1000000)⟩, ⟨28, true, (488811/1000000)⟩, ⟨27, false, (1079/3125)⟩, ⟨16, false, (12139/62500)⟩, ⟨12, true, (361627/1000000)⟩, ⟨25, true, (273679/500000)⟩, ⟨125, true, (423651/1000000)⟩, ⟨24, true, (117887/200000)⟩, ⟨14, false, (368433/500000)⟩, ⟨789, true, (229357/1000000)⟩, ⟨178, true, (245573/1000000)⟩, ⟨578, true, (46601/200000)⟩, ⟨568, true, (15299/40000)⟩, ⟨136, true, (161139/1000000)⟩, ⟨567, true, (272097/1000000)⟩, ⟨145, true, (42847/250000)⟩, ⟨367, true, (176481/1000000)⟩, ⟨379, true, (151107/1000000)⟩, ⟨37, true, (64889/250000)⟩, ⟨467, true, (47433/250000)⟩, ⟨278, true, (24837/200000)⟩, ⟨356, true, (23397/62500)⟩, ⟨47, true, (224809/1000000)⟩, ⟨27, true, (135813/500000)⟩, ⟨256, true, (12327/40000)⟩, ⟨147, true, (3243/10000)⟩, ⟨457, true, (256767/1000000)⟩, ⟨127, true, (76809/250000)⟩, ⟨257, true, (50333/250000)⟩, ⟨347, true, (66139/500000)⟩, ⟨69, true, (54597/500000)⟩, ⟨68, true, (115521/1000000)⟩, ⟨168, true, (94101/250000)⟩, ⟨146, true, (15883/40000)⟩, ⟨148, true, (14329/100000)⟩, ⟨139, true, (169631/1000000)⟩, ⟨149, true, (161053/1000000)⟩, ⟨129, true, (4869/31250)⟩, ⟨359, true, (117489/500000)⟩, ⟨137, true, (222413/1000000)⟩, ⟨235, true, (193557/1000000)⟩, ⟨234, true, (58011/500000)⟩, ⟨239, true, (162449/1000000)⟩, ⟨123, true, (35701/200000)⟩, ⟨16, true, (30611/250000)⟩, ⟨26, true, (146183/1000000)⟩, ⟨57, false, (572873/1000000)⟩, ⟨578, false, (294333/1000000)⟩, ⟨267, true, (103151/500000)⟩, ⟨378, true, (71789/500000)⟩, ⟨678, true, (110257/1000000)⟩, ⟨157, true, (17639/62500)⟩, ⟨15, true, (68009/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 48, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 65, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 185, [58, 87, 9], ⟨156, true, (238821/1000000)⟩⟩, ⟨.polynomial 45, [88, 86, 21], ⟨57, true, (458097/1000000)⟩⟩, ⟨.polynomial 46, [89, 39, 20], ⟨58, true, (147749/250000)⟩⟩, ⟨.polynomial 121, [55, 87, 56], ⟨58, false, (387103/500000)⟩⟩, ⟨.polynomial 47, [54, 41, 42], ⟨18, true, (614369/1000000)⟩⟩, ⟨.polynomial 50, [86, 39, 37], ⟨245, true, (551099/1000000)⟩⟩, ⟨.polynomial 53, [40, 32, 23], ⟨258, true, (279261/500000)⟩⟩, ⟨.polynomial 54, [40, 33, 23], ⟨128, true, (338497/500000)⟩⟩]
def state80 : List Endpoint := [⟨128, true, (338497/500000)⟩, ⟨258, true, (279261/500000)⟩, ⟨245, true, (551099/1000000)⟩, ⟨18, true, (614369/1000000)⟩, ⟨58, false, (387103/500000)⟩, ⟨58, true, (147749/250000)⟩, ⟨57, true, (458097/1000000)⟩, ⟨156, true, (238821/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 55, [62, 34, 64], ⟨268, true, (55093/125000)⟩⟩, ⟨.polynomial 57, [44, 86, 41], ⟨345, true, (96409/200000)⟩⟩, ⟨.polynomial 122, [45, 55, 41], ⟨134, true, (678991/1000000)⟩⟩, ⟨.polynomial 60, [56, 66, 27], ⟨138, true, (152891/250000)⟩⟩, ⟨.polynomial 123, [34, 67, 68], ⟨368, true, (107579/250000)⟩⟩, ⟨.polynomial 124, [68, 36, 28], ⟨389, true, (262021/500000)⟩⟩, ⟨.polynomial 62, [24], ⟨15, true, (361627/1000000)⟩⟩, ⟨.polynomial 126, [5], ⟨135, false, (103591/200000)⟩⟩]
def state81 : List Endpoint := [⟨135, false, (103591/200000)⟩, ⟨15, true, (361627/1000000)⟩, ⟨389, true, (262021/500000)⟩, ⟨368, true, (107579/250000)⟩, ⟨138, true, (152891/250000)⟩, ⟨134, true, (678991/1000000)⟩, ⟨345, true, (96409/200000)⟩, ⟨268, true, (55093/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [87, 97, 44, 45, 18, 98, 95], ⟨378, true, (29467/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [87, 47, 104, 68, 27, 2], ⟨16, true, (25071/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [87, 98, 0, 69, 21, 66, 59], ⟨369, true, (234379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [88, 99, 1, 70, 20, 13, 40], ⟨456, true, (358401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [89, 100, 2, 71, 18, 54, 77], ⟨567, true, (4433/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [90, 101, 3, 72, 18, 14, 94], ⟨568, true, (1579/4000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,5, false⟩, [89, 5, 106, 46, 23, 12, 98], ⟨457, true, (269173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [90, 6, 107, 47, 23, 12, 63], ⟨147, true, (351337/1000000)⟩⟩]
def state82 : List Endpoint := [⟨147, true, (351337/1000000)⟩, ⟨457, true, (269173/1000000)⟩, ⟨568, true, (1579/4000)⟩, ⟨567, true, (4433/15625)⟩, ⟨456, true, (358401/1000000)⟩, ⟨369, true, (234379/1000000)⟩, ⟨16, true, (25071/200000)⟩, ⟨378, true, (29467/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨147, true, (351337/1000000)⟩, ⟨457, true, (269173/1000000)⟩, ⟨568, true, (1579/4000)⟩, ⟨567, true, (4433/15625)⟩, ⟨456, true, (358401/1000000)⟩, ⟨369, true, (234379/1000000)⟩, ⟨378, true, (29467/200000)⟩, ⟨135, false, (103591/200000)⟩, ⟨15, true, (361627/1000000)⟩, ⟨389, true, (262021/500000)⟩, ⟨368, true, (107579/250000)⟩, ⟨138, true, (152891/250000)⟩, ⟨268, true, (55093/125000)⟩, ⟨128, true, (338497/500000)⟩, ⟨18, true, (614369/1000000)⟩, ⟨58, false, (387103/500000)⟩, ⟨156, true, (238821/1000000)⟩, ⟨14, true, (612519/1000000)⟩, ⟨38, true, (248067/500000)⟩, ⟨35, false, (40753/50000)⟩, ⟨35, true, (125021/200000)⟩, ⟨34, true, (616643/1000000)⟩, ⟨28, true, (488811/1000000)⟩, ⟨27, false, (1079/3125)⟩, ⟨25, true, (273679/500000)⟩, ⟨125, true, (423651/1000000)⟩, ⟨24, true, (117887/200000)⟩, ⟨14, false, (368433/500000)⟩, ⟨578, true, (46601/200000)⟩, ⟨136, true, (161139/1000000)⟩, ⟨37, true, (64889/250000)⟩, ⟨467, true, (47433/250000)⟩, ⟨278, true, (24837/200000)⟩, ⟨356, true, (23397/62500)⟩, ⟨47, true, (224809/1000000)⟩, ⟨256, true, (12327/40000)⟩, ⟨127, true, (76809/250000)⟩, ⟨257, true, (50333/250000)⟩, ⟨347, true, (66139/500000)⟩, ⟨69, true, (54597/500000)⟩, ⟨68, true, (115521/1000000)⟩, ⟨168, true, (94101/250000)⟩, ⟨146, true, (15883/40000)⟩, ⟨139, true, (169631/1000000)⟩, ⟨149, true, (161053/1000000)⟩, ⟨129, true, (4869/31250)⟩, ⟨359, true, (117489/500000)⟩, ⟨235, true, (193557/1000000)⟩, ⟨234, true, (58011/500000)⟩, ⟨123, true, (35701/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 23, 24, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 41, 43, 48, 49, 50, 51, 52, 54, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 1,8, true⟩, [58, 6, 72, 30, 14, 11], ⟨178, true, (128893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [58, 5, 76, 77, 27, 25], ⟨26, true, (153219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [59, 6, 77, 78, 23, 22], ⟨36, true, (83683/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [60, 7, 78, 79, 20, 11], ⟨16, true, (131297/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [61, 8, 79, 80, 81, 52, 51], ⟨236, true, (13707/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [32, 47, 1, 81, 32], ⟨146, false, (512569/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [33, 48, 2, 82, 78, 68, 5], ⟨678, true, (113797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [22, 9, 47, 82, 65, 59], ⟨368, false, (496987/1000000)⟩⟩]
def state83 : List Endpoint := [⟨368, false, (496987/1000000)⟩, ⟨678, true, (113797/1000000)⟩, ⟨146, false, (512569/1000000)⟩, ⟨236, true, (13707/125000)⟩, ⟨16, true, (131297/1000000)⟩, ⟨36, true, (83683/500000)⟩, ⟨26, true, (153219/1000000)⟩, ⟨178, true, (128893/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [63, 8, 44, 77, 62, 53], ⟨279, false, (207813/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 9, 45, 78, 79, 76, 20], ⟨378, true, (148021/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,2, false⟩, [62, 38, 0, 75, 87, 34, 32], ⟨27, true, (72253/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, false⟩, [63, 39, 1, 76, 31, 29], ⟨37, true, (261191/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [64, 40, 2, 77, 61, 37, 25], ⟨127, true, (334173/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [65, 41, 3, 78, 8, 48, 25], ⟨267, true, (223001/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, true⟩, [66, 42, 4, 79, 80, 25], ⟨137, true, (114541/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,6, true⟩, [67, 43, 5, 80, 48, 25], ⟨367, true, (719/4000)⟩⟩]
def state84 : List Endpoint := [⟨367, true, (719/4000)⟩, ⟨137, true, (114541/500000)⟩, ⟨267, true, (223001/1000000)⟩, ⟨127, true, (334173/1000000)⟩, ⟨37, true, (261191/1000000)⟩, ⟨27, true, (72253/250000)⟩, ⟨378, true, (148021/1000000)⟩, ⟨279, false, (207813/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,9, true⟩, [68, 44, 6, 81, 62, 25], ⟨379, true, (15731/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,8, false⟩, [69, 45, 7, 82, 69], ⟨578, false, (28989/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,6, false⟩, [70, 46, 8, 83, 47, 34, 59], ⟨167, true, (44101/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,5, false⟩, [70, 18, 9, 4, 38, 27, 34], ⟨57, false, (54907/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 1,8, false⟩, [71, 19, 10, 5, 71], ⟨178, false, (312897/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,1, false⟩, [13, 14, 11, 5, 50, 72], ⟨137, false, (69627/250000)⟩⟩, ⟨.polynomial 64, [11, 56, 91], ⟨24, true, (606821/1000000)⟩⟩, ⟨.polynomial 0, [21, 19, 91], ⟨12, true, (94379/250000)⟩⟩]
def state85 : List Endpoint := [⟨12, true, (94379/250000)⟩, ⟨24, true, (606821/1000000)⟩, ⟨137, false, (69627/250000)⟩, ⟨178, false, (312897/1000000)⟩, ⟨57, false, (54907/100000)⟩, ⟨167, true, (44101/200000)⟩, ⟨578, false, (28989/100000)⟩, ⟨379, true, (15731/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨12, true, (94379/250000)⟩, ⟨24, true, (606821/1000000)⟩, ⟨137, false, (69627/250000)⟩, ⟨178, false, (312897/1000000)⟩, ⟨57, false, (54907/100000)⟩, ⟨167, true, (44101/200000)⟩, ⟨578, false, (28989/100000)⟩, ⟨379, true, (15731/100000)⟩, ⟨367, true, (719/4000)⟩, ⟨137, true, (114541/500000)⟩, ⟨267, true, (223001/1000000)⟩, ⟨127, true, (334173/1000000)⟩, ⟨37, true, (261191/1000000)⟩, ⟨27, true, (72253/250000)⟩, ⟨378, true, (148021/1000000)⟩, ⟨279, false, (207813/500000)⟩, ⟨146, false, (512569/1000000)⟩, ⟨236, true, (13707/125000)⟩, ⟨16, true, (131297/1000000)⟩, ⟨36, true, (83683/500000)⟩, ⟨178, true, (128893/500000)⟩, ⟨147, true, (351337/1000000)⟩, ⟨457, true, (269173/1000000)⟩, ⟨567, true, (4433/15625)⟩, ⟨456, true, (358401/1000000)⟩, ⟨369, true, (234379/1000000)⟩, ⟨135, false, (103591/200000)⟩, ⟨15, true, (361627/1000000)⟩, ⟨58, false, (387103/500000)⟩, ⟨27, false, (1079/3125)⟩, ⟨14, false, (368433/500000)⟩, ⟨578, true, (46601/200000)⟩, ⟨136, true, (161139/1000000)⟩, ⟨467, true, (47433/250000)⟩, ⟨278, true, (24837/200000)⟩, ⟨47, true, (224809/1000000)⟩, ⟨257, true, (50333/250000)⟩, ⟨347, true, (66139/500000)⟩, ⟨69, true, (54597/500000)⟩, ⟨139, true, (169631/1000000)⟩, ⟨149, true, (161053/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 39, 47, 51, 52, 53, 55, 56, 58, 61, 62, 63, 67, 68, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 66, [13, 62, 34], ⟨28, true, (506197/1000000)⟩⟩, ⟨.polynomial 67, [13, 36, 38], ⟨34, true, (309139/500000)⟩⟩, ⟨.polynomial 69, [21, 20, 34], ⟨13, true, (229901/500000)⟩⟩, ⟨.polynomial 1, [15, 65, 17], ⟨38, true, (125553/250000)⟩⟩, ⟨.polynomial 1, [52, 66, 18], ⟨37, false, (41343/125000)⟩⟩, ⟨.polynomial 70, [24, 43, 30], ⟨39, true, (510939/1000000)⟩⟩, ⟨.polynomial 71, [72, 71, 30], ⟨45, true, (544401/1000000)⟩⟩, ⟨.polynomial 74, [72, 70, 30], ⟨57, true, (29357/62500)⟩⟩]
def state86 : List Endpoint := [⟨57, true, (29357/62500)⟩, ⟨45, true, (544401/1000000)⟩, ⟨39, true, (510939/1000000)⟩, ⟨37, false, (41343/125000)⟩, ⟨38, true, (125553/250000)⟩, ⟨13, true, (229901/500000)⟩, ⟨34, true, (309139/500000)⟩, ⟨28, true, (506197/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 76, [26, 71, 13], ⟨17, true, (222401/500000)⟩⟩, ⟨.polynomial 80, [68, 45, 31], ⟨245, true, (112701/200000)⟩⟩, ⟨.polynomial 81, [69, 21, 31], ⟨124, true, (77851/100000)⟩⟩, ⟨.polynomial 82, [70, 21, 44], ⟨246, true, (505733/1000000)⟩⟩, ⟨.polynomial 86, [49, 67, 34], ⟨345, true, (494451/1000000)⟩⟩, ⟨.polynomial 129, [50, 22, 34], ⟨134, true, (712697/1000000)⟩⟩, ⟨.polynomial 186, [51, 22, 47], ⟨346, true, (1568/3125)⟩⟩, ⟨.polynomial 2, [70, 29, 46], ⟨358, true, (237013/500000)⟩⟩]
def state87 : List Endpoint := [⟨358, true, (237013/500000)⟩, ⟨346, true, (1568/3125)⟩, ⟨134, true, (712697/1000000)⟩, ⟨345, true, (494451/1000000)⟩, ⟨246, true, (505733/1000000)⟩, ⟨124, true, (77851/100000)⟩, ⟨245, true, (112701/200000)⟩, ⟨17, true, (222401/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 87, [25, 30, 36], ⟨138, true, (634889/1000000)⟩⟩, ⟨.polynomial 187, [18, 44, 17, 10, 47], ⟨25, true, (144179/250000)⟩⟩, ⟨.polynomial 89, [19, 83, 0, 84, 65], ⟨26, true, (997/6250)⟩⟩, ⟨.polynomial 188, [19, 84, 0, 46, 69], ⟨16, true, (67243/500000)⟩⟩, ⟨.polynomial 189, [18, 47, 17, 13, 50], ⟨35, true, (160783/250000)⟩⟩, ⟨.polynomial 190, [19, 1, 18, 87, 51], ⟨36, true, (85437/500000)⟩⟩, ⟨.polynomial 191, [88, 13, 57, 2, 52], ⟨67, true, (6073/62500)⟩⟩, ⟨.polynomial 192, [50, 0, 88, 14, 27], ⟨16, true, (27867/200000)⟩⟩]
def state88 : List Endpoint := [⟨16, true, (27867/200000)⟩, ⟨67, true, (6073/62500)⟩, ⟨36, true, (85437/500000)⟩, ⟨35, true, (160783/250000)⟩, ⟨16, true, (67243/500000)⟩, ⟨26, true, (997/6250)⟩, ⟨25, true, (144179/250000)⟩, ⟨138, true, (634889/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 193, [91, 60, 6, 85, 53], ⟨235, true, (52391/250000)⟩⟩, ⟨.polynomial 90, [92, 34, 22, 86, 20], ⟨123, true, (193703/1000000)⟩⟩, ⟨.polynomial 91, [93, 33, 20, 87, 21], ⟨239, true, (187901/1000000)⟩⟩, ⟨.polynomial 93, [2, 84, 87, 14, 69], ⟨234, true, (61661/500000)⟩⟩, ⟨.polynomial 131, [2, 83, 89, 84, 30], ⟨235, true, (42149/200000)⟩⟩, ⟨.polynomial 94, [85, 43, 84, 12, 71], ⟨137, true, (14573/62500)⟩⟩, ⟨.polynomial 154, [56, 71, 14, 69, 13], ⟨359, false, (87253/200000)⟩⟩, ⟨.polynomial 194, [21, 71, 20, 84, 75], ⟨145, true, (37229/200000)⟩⟩]
def state89 : List Endpoint := [⟨145, true, (37229/200000)⟩, ⟨359, false, (87253/200000)⟩, ⟨137, true, (14573/62500)⟩, ⟨235, true, (42149/200000)⟩, ⟨234, true, (61661/500000)⟩, ⟨239, true, (187901/1000000)⟩, ⟨123, true, (193703/1000000)⟩, ⟨235, true, (52391/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨145, true, (37229/200000)⟩, ⟨359, false, (87253/200000)⟩, ⟨137, true, (14573/62500)⟩, ⟨235, true, (42149/200000)⟩, ⟨234, true, (61661/500000)⟩, ⟨239, true, (187901/1000000)⟩, ⟨123, true, (193703/1000000)⟩, ⟨16, true, (27867/200000)⟩, ⟨36, true, (85437/500000)⟩, ⟨35, true, (160783/250000)⟩, ⟨25, true, (144179/250000)⟩, ⟨138, true, (634889/1000000)⟩, ⟨358, true, (237013/500000)⟩, ⟨346, true, (1568/3125)⟩, ⟨134, true, (712697/1000000)⟩, ⟨345, true, (494451/1000000)⟩, ⟨246, true, (505733/1000000)⟩, ⟨124, true, (77851/100000)⟩, ⟨245, true, (112701/200000)⟩, ⟨17, true, (222401/500000)⟩, ⟨57, true, (29357/62500)⟩, ⟨37, false, (41343/125000)⟩, ⟨38, true, (125553/250000)⟩, ⟨13, true, (229901/500000)⟩, ⟨34, true, (309139/500000)⟩, ⟨28, true, (506197/1000000)⟩, ⟨12, true, (94379/250000)⟩, ⟨24, true, (606821/1000000)⟩, ⟨137, false, (69627/250000)⟩, ⟨178, false, (312897/1000000)⟩, ⟨57, false, (54907/100000)⟩, ⟨578, false, (28989/100000)⟩, ⟨378, true, (148021/1000000)⟩, ⟨279, false, (207813/500000)⟩, ⟨146, false, (512569/1000000)⟩, ⟨236, true, (13707/125000)⟩, ⟨147, true, (351337/1000000)⟩, ⟨457, true, (269173/1000000)⟩, ⟨135, false, (103591/200000)⟩, ⟨15, true, (361627/1000000)⟩, ⟨58, false, (387103/500000)⟩, ⟨27, false, (1079/3125)⟩, ⟨14, false, (368433/500000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (35878239/62750000)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 46, 47, 48, 49, 53, 54, 58, 59, 60, 61, 62, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 99] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 195, [14, 55, 58, 0, 45], ⟨148, true, (74293/500000)⟩⟩, ⟨.polynomial 156, [11, 1, 40, 19, 49], ⟨125, true, (90183/200000)⟩⟩, ⟨.polynomial 166, [11, 2, 41, 17, 40], ⟨45, true, (144087/250000)⟩⟩, ⟨.polynomial 166, [51, 41, 42, 18, 12], ⟨145, false, (69419/250000)⟩⟩, ⟨.polynomial 96, [1, 56, 43, 58, 0], ⟨59, true, (314149/1000000)⟩⟩, ⟨.polynomial 97, [23, 57, 3, 59, 1], ⟨259, true, (42469/125000)⟩⟩, ⟨.polynomial 98, [21, 58, 63, 60, 2], ⟨359, true, (312103/1000000)⟩⟩, ⟨.polynomial 98, [22, 59, 64, 61, 8], ⟨145, true, (198649/1000000)⟩⟩]
def state90 : List Endpoint := [⟨145, true, (198649/1000000)⟩, ⟨359, true, (312103/1000000)⟩, ⟨259, true, (42469/125000)⟩, ⟨59, true, (314149/1000000)⟩, ⟨145, false, (69419/250000)⟩, ⟨45, true, (144087/250000)⟩, ⟨125, true, (90183/200000)⟩, ⟨148, true, (74293/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 196, [20, 62, 1, 63, 53], ⟨589, true, (64977/500000)⟩⟩, ⟨.polynomial 197, [66, 0, 21, 61, 10], ⟨158, true, (115673/500000)⟩⟩, ⟨.polynomial 167, [36, 2, 49, 27, 52], ⟨125, true, (483837/1000000)⟩⟩, ⟨.polynomial 169, [34, 3, 50, 25, 49], ⟨14, true, (336969/500000)⟩⟩, ⟨.polynomial 169, [35, 4, 51, 26, 54], ⟨135, true, (236861/500000)⟩⟩, ⟨.polynomial 169, [55, 51, 36, 5, 27], ⟨15, false, (1273/3125)⟩⟩, ⟨.polynomial 169, [56, 52, 37, 6, 53], ⟨134, false, (200707/250000)⟩⟩, ⟨.polynomial 198, [38, 5, 54, 26, 53], ⟨18, true, (2027/3125)⟩⟩]
def state91 : List Endpoint := [⟨18, true, (2027/3125)⟩, ⟨134, false, (200707/250000)⟩, ⟨15, false, (1273/3125)⟩, ⟨135, true, (236861/500000)⟩, ⟨14, true, (336969/500000)⟩, ⟨125, true, (483837/1000000)⟩, ⟨158, true, (115673/500000)⟩, ⟨589, true, (64977/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 7, [39, 68, 79, 3, 2], ⟨139, true, (106561/500000)⟩⟩, ⟨.polynomial 199, [56, 53, 36, 9, 59], ⟨157, true, (58467/200000)⟩⟩, ⟨.polynomial 200, [57, 17, 2, 10, 60], ⟨158, true, (49557/200000)⟩⟩, ⟨.polynomial 137, [33, 71, 2, 11, 57], ⟨149, true, (26213/125000)⟩⟩, ⟨.polynomial 139, [31, 72, 3, 1, 58], ⟨189, true, (215951/1000000)⟩⟩, ⟨.polynomial 201, [40, 53, 83, 23, 42], ⟨178, true, (264629/1000000)⟩⟩, ⟨.polynomial 100, [42, 75, 84, 59, 53], ⟨47, true, (118521/500000)⟩⟩, ⟨.polynomial 202, [79, 1, 55, 5, 54], ⟨137, true, (46833/200000)⟩⟩]
def state92 : List Endpoint := [⟨137, true, (46833/200000)⟩, ⟨47, true, (118521/500000)⟩, ⟨178, true, (264629/1000000)⟩, ⟨189, true, (215951/1000000)⟩, ⟨149, true, (26213/125000)⟩, ⟨158, true, (49557/200000)⟩, ⟨157, true, (58467/200000)⟩, ⟨139, true, (106561/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 173, [8, 56, 86, 35, 73], ⟨178, true, (27119/100000)⟩⟩, ⟨.polynomial 203, [9, 78, 87, 24, 54], ⟨48, true, (236953/1000000)⟩⟩, ⟨.polynomial 204, [38, 5, 37, 17, 69], ⟨158, true, (267931/1000000)⟩⟩, ⟨.polynomial 174, [82, 2, 80, 0, 58], ⟨148, true, (43239/250000)⟩⟩, ⟨.polynomial 205, [46, 51, 20, 93, 17, 52, 74], ⟨35, true, (328993/500000)⟩⟩, ⟨.polynomial 206, [81, 53, 12, 26, 22, 17, 67], ⟨49, true, (150851/200000)⟩⟩, ⟨.polynomial 207, [9, 27, 21, 18, 82, 4, 77], ⟨158, true, (278889/1000000)⟩⟩, ⟨.polynomial 104, [37, 95, 90, 2, 66, 70, 82], ⟨136, true, (172263/1000000)⟩⟩]
def state93 : List Endpoint := [⟨136, true, (172263/1000000)⟩, ⟨158, true, (278889/1000000)⟩, ⟨49, true, (150851/200000)⟩, ⟨35, true, (328993/500000)⟩, ⟨148, true, (43239/250000)⟩, ⟨158, true, (267931/1000000)⟩, ⟨48, true, (236953/1000000)⟩, ⟨178, true, (27119/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 105, [49, 96, 91, 29, 48, 71, 66], ⟨25, true, (150657/250000)⟩⟩, ⟨.polynomial 208, [47, 97, 1, 30, 46, 72, 67], ⟨35, true, (677009/1000000)⟩⟩, ⟨.polynomial 209, [6, 0, 45, 31, 92, 73, 19], ⟨58, true, (321763/500000)⟩⟩, ⟨.polynomial 175, [87, 43, 18, 99, 28, 42, 73], ⟨69, true, (76453/500000)⟩⟩, ⟨.polynomial 107, [40, 98, 96, 58, 97, 10, 86], ⟨347, true, (71303/500000)⟩⟩, ⟨.polynomial 11, [40, 99, 93, 62, 98, 2, 86], ⟨257, true, (44257/200000)⟩⟩, ⟨.polynomial 12, [44, 100, 14, 63, 99, 22, 87], ⟨127, true, (172161/500000)⟩⟩, ⟨.polynomial 210, [57, 23, 31, 64, 28, 13, 85], ⟨58, true, (662541/1000000)⟩⟩]
def state94 : List Endpoint := [⟨58, true, (662541/1000000)⟩, ⟨127, true, (172161/500000)⟩, ⟨257, true, (44257/200000)⟩, ⟨347, true, (71303/500000)⟩, ⟨69, true, (76453/500000)⟩, ⟨58, true, (321763/500000)⟩, ⟨35, true, (677009/1000000)⟩, ⟨25, true, (150657/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨58, true, (662541/1000000)⟩, ⟨127, true, (172161/500000)⟩, ⟨257, true, (44257/200000)⟩, ⟨347, true, (71303/500000)⟩, ⟨69, true, (76453/500000)⟩, ⟨25, true, (150657/250000)⟩, ⟨136, true, (172263/1000000)⟩, ⟨158, true, (278889/1000000)⟩, ⟨49, true, (150851/200000)⟩, ⟨148, true, (43239/250000)⟩, ⟨48, true, (236953/1000000)⟩, ⟨137, true, (46833/200000)⟩, ⟨47, true, (118521/500000)⟩, ⟨149, true, (26213/125000)⟩, ⟨139, true, (106561/500000)⟩, ⟨18, true, (2027/3125)⟩, ⟨134, false, (200707/250000)⟩, ⟨135, true, (236861/500000)⟩, ⟨14, true, (336969/500000)⟩, ⟨589, true, (64977/500000)⟩, ⟨145, true, (198649/1000000)⟩, ⟨359, true, (312103/1000000)⟩, ⟨259, true, (42469/125000)⟩, ⟨59, true, (314149/1000000)⟩, ⟨45, true, (144087/250000)⟩, ⟨235, true, (42149/200000)⟩, ⟨239, true, (187901/1000000)⟩, ⟨123, true, (193703/1000000)⟩, ⟨138, true, (634889/1000000)⟩, ⟨358, true, (237013/500000)⟩, ⟨346, true, (1568/3125)⟩, ⟨134, true, (712697/1000000)⟩, ⟨345, true, (494451/1000000)⟩, ⟨124, true, (77851/100000)⟩, ⟨245, true, (112701/200000)⟩, ⟨37, false, (41343/125000)⟩, ⟨38, true, (125553/250000)⟩, ⟨13, true, (229901/500000)⟩, ⟨12, true, (94379/250000)⟩, ⟨24, true, (606821/1000000)⟩, ⟨137, false, (69627/250000)⟩, ⟨57, false, (54907/100000)⟩, ⟨578, false, (28989/100000)⟩, ⟨279, false, (207813/500000)⟩, ⟨146, false, (512569/1000000)⟩, ⟨135, false, (103591/200000)⟩, ⟨15, true, (361627/1000000)⟩, ⟨58, false, (387103/500000)⟩, ⟨27, false, (1079/3125)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 16, 17, 20, 23, 24, 25, 27, 28, 31, 32, 33, 34, 35, 37, 43, 45, 46, 51, 52, 53, 54, 55, 57, 58, 61, 62, 63, 66, 67, 68, 70, 71, 73, 74, 78, 79, 80, 81, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 176, [34, 63, 2, 10, 61, 0, 54], ⟨457, true, (295941/1000000)⟩⟩, ⟨.polynomial 211, [33, 16, 21, 37, 18, 11, 17], ⟨58, true, (165893/250000)⟩⟩, ⟨.polynomial 212, [33, 6, 8, 10, 32, 66, 46], ⟨39, true, (557133/1000000)⟩⟩, ⟨.polynomial 213, [10, 0, 31, 26, 32, 67, 48], ⟨89, true, (96271/125000)⟩⟩, ⟨.polynomial 214, [22, 26, 17, 9, 68, 38, 56], ⟨125, true, (97161/200000)⟩⟩, ⟨.polynomial 215, [29, 6, 4, 43, 17, 0, 56], ⟨57, true, (24263/50000)⟩⟩, ⟨.polynomial 216, [5, 33, 65, 39, 9, 1, 56], ⟨127, true, (176867/500000)⟩⟩, ⟨.polynomial 217, [16, 69, 35, 68, 67, 0, 23], ⟨278, true, (134557/1000000)⟩⟩]
def state95 : List Endpoint := [⟨278, true, (134557/1000000)⟩, ⟨127, true, (176867/500000)⟩, ⟨57, true, (24263/50000)⟩, ⟨125, true, (97161/200000)⟩, ⟨89, true, (96271/125000)⟩, ⟨39, true, (557133/1000000)⟩, ⟨58, true, (165893/250000)⟩, ⟨457, true, (295941/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 218, [63, 69, 21, 10, 65, 1, 51], ⟨145, true, (211609/1000000)⟩⟩, ⟨.polynomial 219, [3, 69, 72, 41, 7, 12, 51], ⟨34, true, (320367/500000)⟩⟩, ⟨.polynomial 220, [29, 0, 6, 42, 33, 70, 57], ⟨349, true, (318579/500000)⟩⟩, ⟨.polynomial 178, [50, 28, 29, 36, 49, 43, 62], ⟨35, true, (351489/500000)⟩⟩, ⟨.polynomial 112, [51, 71, 73, 0, 24, 37, 62], ⟨27, true, (152659/500000)⟩⟩, ⟨.polynomial 112, [52, 72, 74, 1, 25, 38, 61], ⟨345, true, (49747/100000)⟩⟩, ⟨.polynomial 221, [32, 35, 27, 2, 78, 0, 59], ⟨49, true, (780029/1000000)⟩⟩, ⟨.polynomial 221, [33, 36, 28, 3, 79, 1, 67], ⟨135, true, (6017/12500)⟩⟩]
def state96 : List Endpoint := [⟨135, true, (6017/12500)⟩, ⟨49, true, (780029/1000000)⟩, ⟨345, true, (49747/100000)⟩, ⟨27, true, (152659/500000)⟩, ⟨35, true, (351489/500000)⟩, ⟨349, true, (318579/500000)⟩, ⟨34, true, (320367/500000)⟩, ⟨145, true, (211609/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨135, true, (6017/12500)⟩, ⟨49, true, (780029/1000000)⟩, ⟨345, true, (49747/100000)⟩, ⟨27, true, (152659/500000)⟩, ⟨35, true, (351489/500000)⟩, ⟨349, true, (318579/500000)⟩, ⟨145, true, (211609/1000000)⟩, ⟨278, true, (134557/1000000)⟩, ⟨457, true, (295941/1000000)⟩, ⟨257, true, (44257/200000)⟩, ⟨347, true, (71303/500000)⟩, ⟨25, true, (150657/250000)⟩, ⟨48, true, (236953/1000000)⟩, ⟨137, true, (46833/200000)⟩, ⟨149, true, (26213/125000)⟩, ⟨139, true, (106561/500000)⟩, ⟨14, true, (336969/500000)⟩, ⟨359, true, (312103/1000000)⟩, ⟨59, true, (314149/1000000)⟩, ⟨45, true, (144087/250000)⟩, ⟨239, true, (187901/1000000)⟩, ⟨37, false, (41343/125000)⟩, ⟨13, true, (229901/500000)⟩, ⟨12, true, (94379/250000)⟩, ⟨24, true, (606821/1000000)⟩, ⟨137, false, (69627/250000)⟩, ⟨57, false, (54907/100000)⟩, ⟨135, false, (103591/200000)⟩, ⟨15, true, (361627/1000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (85072805087/151250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 7, 8, 15, 18, 19, 21, 26, 27, 29, 30, 34, 37, 39, 40, 42, 51, 53, 54, 55, 56, 57, 61, 62, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 27, [35, 4, 40, 2, 12, 38, 29], ⟨47, true, (25179/100000)⟩⟩, ⟨.polynomial 222, [25, 39, 20, 40, 12, 11, 22], ⟨245, true, (592521/1000000)⟩⟩, ⟨.polynomial 181, [26, 15, 18, 41, 25, 12, 32], ⟨37, true, (36881/125000)⟩⟩, ⟨.polynomial 223, [9, 0, 31, 13, 19, 41, 28], ⟨45, true, (39649/62500)⟩⟩, ⟨.polynomial 223, [36, 29, 32, 14, 20, 42, 1], ⟨145, false, (264107/1000000)⟩⟩, ⟨.polynomial 114, [41, 2, 23, 15, 6, 43, 37], ⟨379, true, (52457/250000)⟩⟩, ⟨.polynomial 224, [37, 31, 20, 3, 47, 16, 22], ⟨379, false, (235371/1000000)⟩⟩, ⟨.polynomial 224, [23, 1, 21, 4, 48, 17, 38], ⟨137, true, (128999/500000)⟩⟩]
def state97 : List Endpoint := [⟨137, true, (128999/500000)⟩, ⟨379, false, (235371/1000000)⟩, ⟨379, true, (52457/250000)⟩, ⟨145, false, (264107/1000000)⟩, ⟨45, true, (39649/62500)⟩, ⟨37, true, (36881/125000)⟩, ⟨245, true, (592521/1000000)⟩, ⟨47, true, (25179/100000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 162, [42, 18, 22, 46, 44, 0, 1], ⟨145, true, (48229/200000)⟩⟩, ⟨.polynomial 162, [43, 19, 23, 47, 45, 1, 4], ⟨379, true, (214907/1000000)⟩⟩, ⟨.polynomial 225, [34, 25, 26, 30, 33, 15, 40], ⟨39, true, (283229/500000)⟩⟩, ⟨.polynomial 226, [7, 1, 19, 0, 10, 28, 37], ⟨349, true, (348367/500000)⟩⟩, ⟨.polynomial 31, [15, 49, 19, 8, 52, 10, 45], ⟨457, true, (150107/500000)⟩⟩, ⟨.polynomial 227, [39, 43, 22, 29, 16, 4, 24], ⟨147, false, (53619/125000)⟩⟩, ⟨.polynomial 228, [14, 13, 42, 24, 36, 1, 0], ⟨35, true, (724581/1000000)⟩⟩, ⟨.polynomial 182, [42, 46, 43, 3, 37, 51, 29], ⟨35, false, (333841/500000)⟩⟩]
def state98 : List Endpoint := [⟨35, false, (333841/500000)⟩, ⟨35, true, (724581/1000000)⟩, ⟨147, false, (53619/125000)⟩, ⟨457, true, (150107/500000)⟩, ⟨349, true, (348367/500000)⟩, ⟨39, true, (283229/500000)⟩, ⟨379, true, (214907/1000000)⟩, ⟨145, true, (48229/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmpppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hCFQ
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 1) (u := 0) (low := (724581/1000000)) (high := (333841/500000))
    hstate98 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRmpppp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmpppppm
