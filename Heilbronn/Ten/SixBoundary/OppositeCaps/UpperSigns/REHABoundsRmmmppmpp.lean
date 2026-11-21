module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpp

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((706859220073/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (5,7,8) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  let tb9 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb1
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht1 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,5) true) :: tb9
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 5 true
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (-1,[137, 467]), (1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 52], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [14, 59, 34], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [15, 59, 34], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [7, 51, 27], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [4, 37, 34], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [72, 64, 69, 68, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [72, 47, 70, 52, 10], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [56, 46, 54, 48, 10], ⟨127, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 39, 71, 58, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [72, 39, 3, 42, 9], ⟨36, true, (58041/250000)⟩⟩, ⟨.polynomial 10, [48, 40, 47, 43, 10], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [70, 44, 69, 45, 24], ⟨156, true, (230777/1000000)⟩⟩, ⟨.polynomial 12, [76, 35, 65, 61, 22], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 13, [58, 43, 55, 46, 8], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [74, 46, 71, 50, 11], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [51, 33, 44, 37, 14], ⟨147, true, (25011/200000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (25011/200000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (230777/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 42, 72, 51, 25], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [63, 37, 4, 42, 19], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 18, [6, 85, 48, 83, 51, 82, 18], ⟨26, true, (123163/1000000)⟩⟩, ⟨.polynomial 19, [53, 71, 49, 76, 52, 73, 14], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 20, [82, 53, 75, 58, 81, 54, 33], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 21, [68, 38, 60, 0, 67, 39, 17], ⟨479, true, (150249/1000000)⟩⟩, ⟨.polynomial 22, [85, 40, 55, 76, 80, 51, 20], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 23, [86, 39, 6, 75, 14, 42, 30], ⟨367, true, (47159/500000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (150249/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (123163/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 64, 11, 46, 70, 42, 28], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 25, [63, 43, 53, 1, 59, 47, 26], ⟨567, true, (100031/1000000)⟩⟩, ⟨.polynomial 26, [39, 16, 59], ⟨56, false, (551331/1000000)⟩⟩, ⟨.polynomial 27, [40, 7, 84], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 28, [88, 85, 13], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [89, 80, 7], ⟨49, true, (336249/1000000)⟩⟩, ⟨.polynomial 30, [87, 82, 4], ⟨56, true, (286031/1000000)⟩⟩, ⟨.polynomial 31, [17, 76, 64], ⟨235, true, (288863/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (288863/1000000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨49, true, (336249/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47159/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 8, 54], ⟨347, true, (75067/250000)⟩⟩, ⟨.polynomial 33, [66, 9, 7], ⟨357, true, (287349/1000000)⟩⟩, ⟨.polynomial 34, [63, 10, 52], ⟨136, true, (140159/500000)⟩⟩, ⟨.polynomial 35, [90, 8], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (128637/1000000)⟩⟩, ⟨.polynomial 37, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 38, [72], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [54, 87, 100, 20, 103, 43], ⟨126, false, (627687/1000000)⟩⟩]
def state4 : List Endpoint := [⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨357, true, (287349/1000000)⟩, ⟨347, true, (75067/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [55, 88, 101, 21, 33, 43], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 89, 102, 22, 11, 87], ⟨469, true, (138859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [55, 75, 11, 32, 55], ⟨36, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [56, 76, 12, 33, 55, 51], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 77, 13, 34, 7, 44], ⟨136, false, (96763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [58, 78, 14, 35, 9, 79], ⟨156, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [59, 79, 15, 36, 102, 29], ⟨568, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [60, 13, 104, 27, 18, 85], ⟨457, true, (21561/200000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (21561/200000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (138859/1000000)⟩, ⟨269, false, (626307/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨457, true, (21561/200000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (138859/1000000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨347, true, (75067/250000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (150249/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨147, true, (25011/200000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 35, 37, 40, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 63, 64, 66, 68, 69, 70, 73, 74, 75, 76, 77, 81, 83, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 108, 109, 111, 112, 115] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [43, 0, 75, 76, 45, 38], ⟨247, false, (118289/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [44, 1, 76, 77, 41, 53], ⟨578, false, (124051/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [21, 22, 72, 77, 82, 17, 31], ⟨237, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [7, 50, 73, 75, 20, 57, 56], ⟨457, true, (32171/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 32, 36, 70, 66, 55, 52], ⟨579, true, (119537/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 55, 66, 72, 67, 56, 0], ⟨569, true, (126419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [42, 30, 66, 72, 74, 36], ⟨127, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [15, 54, 68, 0, 75, 32], ⟨147, true, (5063/40000)⟩⟩]
def state6 : List Endpoint := [⟨147, true, (5063/40000)⟩, ⟨127, true, (1634/15625)⟩, ⟨569, true, (126419/1000000)⟩, ⟨579, true, (119537/1000000)⟩, ⟨457, true, (32171/250000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (124051/200000)⟩, ⟨247, false, (118289/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 55, 69, 1, 73, 34, 14], ⟨479, true, (192919/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 56, 70, 2, 71, 57, 3], ⟨579, true, (63063/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [17, 31, 70, 71, 89, 83, 81], ⟨17, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [45, 36, 24, 42, 20, 21], ⟨456, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [46, 4, 67, 26, 21, 22], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 15, 26, 69, 91, 24], ⟨36, true, (117801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [47, 16, 27, 70, 58, 26], ⟨56, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [48, 17, 28, 71, 74, 73], ⟨346, true, (22627/200000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (117801/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (63063/500000)⟩, ⟨479, true, (192919/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [34, 36, 38, 72, 73, 68, 65], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [20, 64, 39, 72, 75, 42], ⟨147, true, (40201/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [16, 64, 19, 38, 33, 15, 87], ⟨236, true, (128271/1000000)⟩⟩, ⟨.polynomial 0, [89, 41], ⟨35, true, (86771/125000)⟩⟩, ⟨.polynomial 39, [70, 41], ⟨249, true, (86771/125000)⟩⟩, ⟨.polynomial 40, [41, 68], ⟨135, true, (699881/1000000)⟩⟩, ⟨.polynomial 41, [8, 99, 6], ⟨34, true, (441737/1000000)⟩⟩, ⟨.polynomial 42, [99, 98, 19], ⟨45, true, (78671/250000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (78671/250000)⟩, ⟨34, true, (441737/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨236, true, (128271/1000000)⟩, ⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨45, true, (78671/250000)⟩, ⟨34, true, (441737/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨236, true, (128271/1000000)⟩, ⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (63063/500000)⟩, ⟨479, true, (192919/1000000)⟩, ⟨127, true, (1634/15625)⟩, ⟨568, true, (4221/40000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 25, 27, 28, 29, 34, 35, 37, 40, 44, 47, 50, 51, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [64, 12, 6], ⟨14, true, (374423/1000000)⟩⟩, ⟨.polynomial 44, [13, 61, 41], ⟨16, true, (306619/1000000)⟩⟩, ⟨.polynomial 45, [7, 57, 50], ⟨235, true, (314271/1000000)⟩⟩, ⟨.polynomial 46, [57, 55, 16], ⟨259, true, (156063/500000)⟩⟩, ⟨.polynomial 47, [46, 11, 43], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 48, [29, 21, 44], ⟨578, true, (74639/250000)⟩⟩, ⟨.polynomial 8, [73, 33, 10, 65, 39], ⟨38, true, (24451/250000)⟩⟩, ⟨.polynomial 9, [11, 29, 28, 55, 35], ⟨36, true, (47131/200000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (47131/200000)⟩, ⟨38, true, (24451/250000)⟩, ⟨578, true, (74639/250000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨259, true, (156063/500000)⟩, ⟨235, true, (314271/1000000)⟩, ⟨16, true, (306619/1000000)⟩, ⟨14, true, (374423/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [7, 65, 73, 66, 46], ⟨146, true, (36001/250000)⟩⟩, ⟨.polynomial 12, [75, 35, 70, 67, 45], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 50, [60, 50, 57, 1, 27], ⟨147, true, (161083/1000000)⟩⟩, ⟨.polynomial 51, [76, 66, 34, 68, 22], ⟨26, true, (169359/1000000)⟩⟩, ⟨.polynomial 52, [76, 37, 75, 1, 22], ⟨17, true, (121579/1000000)⟩⟩, ⟨.polynomial 53, [77, 7, 76, 8, 23], ⟨78, true, (41277/200000)⟩⟩, ⟨.polynomial 54, [78, 27, 77, 28, 24], ⟨79, true, (108473/1000000)⟩⟩, ⟨.polynomial 16, [8, 59, 77, 64, 50], ⟨358, true, (48897/500000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (48897/500000)⟩, ⟨79, true, (108473/1000000)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨26, true, (169359/1000000)⟩, ⟨147, true, (161083/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨146, true, (36001/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 17, [19, 57, 6, 59, 46], ⟨149, true, (24453/250000)⟩⟩, ⟨.polynomial 55, [39, 81, 57, 18, 64, 82, 53], ⟨367, true, (20133/200000)⟩⟩, ⟨.polynomial 20, [17, 66, 16, 69, 83, 20, 55], ⟨146, true, (157193/1000000)⟩⟩, ⟨.polynomial 22, [23, 59, 67, 6, 42, 66, 38], ⟨157, true, (8239/40000)⟩⟩, ⟨.polynomial 24, [3, 73, 10, 62, 23, 60, 52], ⟨679, true, (94407/1000000)⟩⟩, ⟨.polynomial 25, [72, 61, 67, 3, 23, 63, 50], ⟨567, true, (101549/1000000)⟩⟩, ⟨.polynomial 56, [22, 61, 85, 29, 86, 38, 32], ⟨68, true, (46127/250000)⟩⟩, ⟨.polynomial 57, [11, 88, 80], ⟨24, true, (355359/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (355359/1000000)⟩, ⟨68, true, (46127/250000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (94407/1000000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩, ⟨367, true, (20133/200000)⟩, ⟨149, true, (24453/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [88, 9, 38], ⟨49, true, (49299/125000)⟩⟩, ⟨.polynomial 30, [88, 85, 3], ⟨56, true, (287549/1000000)⟩⟩, ⟨.polynomial 58, [13, 86, 66], ⟨16, true, (307579/1000000)⟩⟩, ⟨.polynomial 59, [59, 84, 8], ⟨126, false, (313151/500000)⟩⟩, ⟨.polynomial 33, [76, 10, 6], ⟨357, true, (147607/500000)⟩⟩, ⟨.polynomial 34, [76, 11, 69], ⟨136, true, (57333/200000)⟩⟩, ⟨.polynomial 60, [8, 46, 69], ⟨578, true, (150037/500000)⟩⟩, ⟨.polynomial 61, [4, 48], ⟨13, true, (162113/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (162113/1000000)⟩, ⟨578, true, (150037/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩, ⟨126, false, (313151/500000)⟩, ⟨16, true, (307579/1000000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨49, true, (49299/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [5, 41], ⟨15, true, (32079/200000)⟩⟩, ⟨.polynomial 38, [35], ⟨345, false, (300119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [72, 91, 99, 22, 9, 37], ⟨469, true, (73359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [72, 83, 9, 27, 72], ⟨36, false, (247973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [73, 84, 10, 28, 4, 64], ⟨136, false, (95749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [74, 85, 11, 29, 4, 39], ⟨156, true, (123313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [75, 86, 12, 30, 100, 22], ⟨568, true, (105719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 0, 16, 13, 106, 36, 98], ⟨236, true, (139579/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (139579/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨156, true, (123313/500000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨469, true, (73359/500000)⟩, ⟨345, false, (300119/1000000)⟩, ⟨15, true, (32079/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (139579/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨156, true, (123313/500000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨469, true, (73359/500000)⟩, ⟨345, false, (300119/1000000)⟩, ⟨15, true, (32079/200000)⟩, ⟨13, true, (162113/1000000)⟩, ⟨578, true, (150037/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩, ⟨126, false, (313151/500000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨24, true, (355359/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (94407/1000000)⟩, ⟨157, true, (8239/40000)⟩, ⟨146, true, (157193/1000000)⟩, ⟨367, true, (20133/200000)⟩, ⟨149, true, (24453/250000)⟩, ⟨358, true, (48897/500000)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨147, true, (161083/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨259, true, (156063/500000)⟩, ⟨45, true, (78671/250000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨346, true, (22627/200000)⟩, ⟨479, true, (192919/1000000)⟩, ⟨127, true, (1634/15625)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 35, 36, 40, 43, 44, 48, 54, 55, 58, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [42, 9, 22, 71, 45, 21], ⟨357, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [35, 49, 69, 24, 29, 55, 54], ⟨457, true, (66377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [42, 26, 35, 66, 29, 53, 51], ⟨579, true, (133271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [42, 35, 63, 67, 69, 28], ⟨127, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 52, 65, 0, 33, 24, 9], ⟨479, true, (38909/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [42, 23, 15, 36, 80, 19, 79], ⟨26, true, (89403/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 8, 16, 62, 36, 14], ⟨36, true, (122117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [43, 9, 17, 63, 52, 14], ⟨56, false, (479811/1000000)⟩⟩]
def state14 : List Endpoint := [⟨56, false, (479811/1000000)⟩, ⟨36, true, (122117/500000)⟩, ⟨26, true, (89403/500000)⟩, ⟨479, true, (38909/200000)⟩, ⟨127, true, (52381/500000)⟩, ⟨579, true, (133271/1000000)⟩, ⟨457, true, (66377/500000)⟩, ⟨357, false, (566733/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [44, 10, 18, 64, 67, 66], ⟨346, true, (11403/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [45, 26, 64, 20, 15, 44], ⟨457, false, (5443/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 25, 29, 66, 67, 62, 36], ⟨468, true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 59, 30, 66, 69, 29], ⟨147, true, (3307/20000)⟩⟩, ⟨.polynomial 0, [80, 31], ⟨35, true, (140103/200000)⟩⟩, ⟨.polynomial 39, [63, 29], ⟨249, true, (694257/1000000)⟩⟩, ⟨.polynomial 40, [29, 62], ⟨135, true, (701399/1000000)⟩⟩, ⟨.polynomial 62, [9, 88, 80], ⟨24, true, (182403/500000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (182403/500000)⟩, ⟨135, true, (701399/1000000)⟩, ⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨147, true, (3307/20000)⟩, ⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩, ⟨346, true, (11403/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [9, 89, 7], ⟨34, true, (7051/15625)⟩⟩, ⟨.polynomial 42, [89, 88, 15], ⟨45, true, (159377/500000)⟩⟩, ⟨.polynomial 45, [18, 81, 74], ⟨235, true, (325579/1000000)⟩⟩, ⟨.polynomial 46, [81, 79, 16], ⟨259, true, (319271/1000000)⟩⟩, ⟨.polynomial 63, [16, 81, 68], ⟨126, true, (145381/500000)⟩⟩, ⟨.polynomial 47, [71, 10, 68], ⟨478, true, (157179/500000)⟩⟩, ⟨.polynomial 48, [37, 23, 69], ⟨578, true, (75067/250000)⟩⟩, ⟨.polynomial 8, [98, 44, 10, 90, 64], ⟨38, true, (98597/1000000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (98597/1000000)⟩, ⟨578, true, (75067/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨126, true, (145381/500000)⟩, ⟨259, true, (319271/1000000)⟩, ⟨235, true, (325579/1000000)⟩, ⟨45, true, (159377/500000)⟩, ⟨34, true, (7051/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [11, 34, 32, 80, 60], ⟨36, true, (24631/100000)⟩⟩, ⟨.polynomial 12, [99, 45, 94, 91, 69], ⟨129, true, (19559/200000)⟩⟩, ⟨.polynomial 52, [98, 43, 97, 14, 16], ⟨17, true, (12689/100000)⟩⟩, ⟨.polynomial 53, [99, 4, 98, 5, 17], ⟨78, true, (13127/62500)⟩⟩, ⟨.polynomial 54, [100, 25, 99, 23, 18], ⟨79, true, (56011/500000)⟩⟩, ⟨.polynomial 16, [5, 81, 99, 86, 72], ⟨358, true, (24473/250000)⟩⟩, ⟨.polynomial 17, [16, 79, 4, 81, 68], ⟨149, true, (3057/31250)⟩⟩, ⟨.polynomial 64, [10, 103, 79, 15, 27, 104, 75], ⟨267, true, (46953/500000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (56011/500000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨129, true, (19559/200000)⟩, ⟨36, true, (24631/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (56011/500000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨129, true, (19559/200000)⟩, ⟨36, true, (24631/100000)⟩, ⟨478, true, (157179/500000)⟩, ⟨259, true, (319271/1000000)⟩, ⟨235, true, (325579/1000000)⟩, ⟨45, true, (159377/500000)⟩, ⟨34, true, (7051/15625)⟩, ⟨24, true, (182403/500000)⟩, ⟨135, true, (701399/1000000)⟩, ⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨147, true, (3307/20000)⟩, ⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨26, true, (89403/500000)⟩, ⟨479, true, (38909/200000)⟩, ⟨127, true, (52381/500000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33, 35, 36, 42, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [29, 67, 45, 12, 52, 68, 41], ⟨367, true, (51313/500000)⟩⟩, ⟨.polynomial 65, [46, 57, 48, 15, 18, 54, 26], ⟨146, true, (162499/1000000)⟩⟩, ⟨.polynomial 22, [18, 47, 55, 7, 32, 54, 30], ⟨157, true, (52269/250000)⟩⟩, ⟨.polynomial 24, [4, 3, 9, 50, 18, 48, 40], ⟨679, true, (94521/1000000)⟩⟩, ⟨.polynomial 25, [60, 49, 55, 3, 18, 51, 38], ⟨567, true, (101987/1000000)⟩⟩, ⟨.polynomial 56, [16, 49, 71, 23, 72, 31, 24], ⟨68, true, (37783/200000)⟩⟩, ⟨.polynomial 29, [73, 9, 29], ⟨49, true, (399567/1000000)⟩⟩, ⟨.polynomial 30, [73, 70, 2], ⟨56, true, (287987/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (287987/1000000)⟩, ⟨49, true, (399567/1000000)⟩, ⟨68, true, (37783/200000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (94521/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨367, true, (51313/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [13, 71, 53], ⟨16, true, (31289/100000)⟩⟩, ⟨.polynomial 59, [46, 69, 7], ⟨126, false, (155249/250000)⟩⟩, ⟨.polynomial 66, [70, 10, 57], ⟨247, true, (139953/500000)⟩⟩, ⟨.polynomial 33, [64, 10, 6], ⟨357, true, (297613/1000000)⟩⟩, ⟨.polynomial 34, [64, 11, 57], ⟨136, true, (144313/500000)⟩⟩, ⟨.polynomial 60, [8, 39, 57], ⟨578, true, (150353/500000)⟩⟩, ⟨.polynomial 61, [5, 41], ⟨13, true, (166463/1000000)⟩⟩, ⟨.polynomial 35, [6, 36], ⟨15, true, (166137/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (166137/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨578, true, (150353/500000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨247, true, (139953/500000)⟩, ⟨126, false, (155249/250000)⟩, ⟨16, true, (31289/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [30], ⟨345, false, (298601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 77, 85, 39, 10, 32], ⟨469, true, (36857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [60, 71, 10, 25, 60], ⟨36, false, (123877/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [61, 72, 11, 26, 4, 52], ⟨136, false, (95569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [62, 73, 12, 27, 4, 34], ⟨156, true, (62021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [63, 74, 13, 28, 86, 23], ⟨568, true, (529/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 0, 16, 14, 92, 32, 84], ⟨236, true, (17891/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [62, 9, 27, 89, 65, 25], ⟨357, false, (140769/250000)⟩⟩]
def state20 : List Endpoint := [⟨357, false, (140769/250000)⟩, ⟨236, true, (17891/125000)⟩, ⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨469, true, (36857/250000)⟩, ⟨345, false, (298601/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [55, 69, 87, 29, 35, 75, 74], ⟨457, true, (33349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 42, 49, 14, 34, 73, 71], ⟨579, true, (27137/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [62, 49, 83, 15, 87, 32], ⟨127, true, (104867/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 72, 27, 0, 42, 28, 9], ⟨479, true, (97761/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 26, 15, 48, 98, 41, 97], ⟨26, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [62, 8, 16, 82, 45, 14], ⟨36, true, (248339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [63, 9, 17, 83, 72, 14], ⟨56, false, (477241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [64, 10, 18, 84, 87, 86], ⟨346, true, (57153/500000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨36, true, (248339/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (97761/500000)⟩, ⟨127, true, (104867/1000000)⟩, ⟨579, true, (27137/200000)⟩, ⟨457, true, (33349/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨36, true, (248339/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (97761/500000)⟩, ⟨127, true, (104867/1000000)⟩, ⟨579, true, (27137/200000)⟩, ⟨457, true, (33349/250000)⟩, ⟨357, false, (140769/250000)⟩, ⟨236, true, (17891/125000)⟩, ⟨568, true, (529/5000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨345, false, (298601/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (94521/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨367, true, (51313/500000)⟩, ⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 19, 20, 24, 27, 28, 29, 30, 31, 32, 33, 34, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [29, 20, 48, 16, 13, 28], ⟨457, false, (33971/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 19, 23, 50, 51, 46, 27], ⟨468, true, (3239/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 43, 24, 50, 53, 23], ⟨147, true, (33339/200000)⟩⟩, ⟨.polynomial 0, [62, 25], ⟨35, true, (175619/250000)⟩⟩, ⟨.polynomial 39, [47, 23], ⟨249, true, (694371/1000000)⟩⟩, ⟨.polynomial 40, [23, 46], ⟨135, true, (701837/1000000)⟩⟩, ⟨.polynomial 62, [9, 70, 62], ⟨24, true, (46063/125000)⟩⟩, ⟨.polynomial 41, [9, 71, 7], ⟨34, true, (91129/200000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (91129/200000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (694371/1000000)⟩, ⟨35, true, (175619/250000)⟩, ⟨147, true, (33339/200000)⟩, ⟨468, true, (3239/25000)⟩, ⟨457, false, (33971/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [71, 70, 15], ⟨45, true, (79849/250000)⟩⟩, ⟨.polynomial 45, [18, 64, 58], ⟨235, true, (41141/125000)⟩⟩, ⟨.polynomial 46, [64, 63, 16], ⟨259, true, (64337/200000)⟩⟩, ⟨.polynomial 63, [16, 34, 52], ⟨126, true, (291773/1000000)⟩⟩, ⟨.polynomial 47, [55, 10, 52], ⟨478, true, (7889/25000)⟩⟩, ⟨.polynomial 48, [31, 23, 53], ⟨578, true, (300787/1000000)⟩⟩, ⟨.polynomial 8, [80, 39, 10, 72, 48], ⟨38, true, (98851/1000000)⟩⟩, ⟨.polynomial 9, [11, 30, 29, 64, 44], ⟨36, true, (49797/200000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (49797/200000)⟩, ⟨38, true, (98851/1000000)⟩, ⟨578, true, (300787/1000000)⟩, ⟨478, true, (7889/25000)⟩, ⟨126, true, (291773/1000000)⟩, ⟨259, true, (64337/200000)⟩, ⟨235, true, (41141/125000)⟩, ⟨45, true, (79849/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [81, 40, 76, 73, 53], ⟨129, true, (24449/250000)⟩⟩, ⟨.polynomial 52, [80, 37, 79, 14, 16], ⟨17, true, (12859/100000)⟩⟩, ⟨.polynomial 53, [81, 4, 80, 5, 17], ⟨78, true, (52729/250000)⟩⟩, ⟨.polynomial 54, [82, 25, 81, 23, 18], ⟨79, true, (5667/50000)⟩⟩, ⟨.polynomial 16, [5, 65, 81, 70, 56], ⟨358, true, (97923/1000000)⟩⟩, ⟨.polynomial 17, [16, 63, 4, 65, 52], ⟨149, true, (48919/500000)⟩⟩, ⟨.polynomial 64, [10, 85, 63, 15, 27, 86, 59], ⟨267, true, (94501/1000000)⟩⟩, ⟨.polynomial 55, [38, 86, 64, 15, 71, 87, 60], ⟨367, true, (103409/1000000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (103409/1000000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨79, true, (5667/50000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨129, true, (24449/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [65, 76, 67, 18, 21, 73, 32], ⟨146, true, (163849/1000000)⟩⟩, ⟨.polynomial 22, [21, 66, 74, 7, 42, 73, 37], ⟨157, true, (21003/100000)⟩⟩, ⟨.polynomial 24, [4, 3, 9, 69, 21, 67, 59], ⟨679, true, (94601/1000000)⟩⟩, ⟨.polynomial 25, [79, 68, 74, 3, 21, 70, 57], ⟨567, true, (102143/1000000)⟩⟩, ⟨.polynomial 56, [19, 68, 90, 26, 91, 38, 27], ⟨68, true, (189839/1000000)⟩⟩, ⟨.polynomial 29, [92, 9, 33], ⟨49, true, (200931/500000)⟩⟩, ⟨.polynomial 30, [92, 89, 2], ⟨56, true, (288143/1000000)⟩⟩, ⟨.polynomial 58, [13, 90, 72], ⟨16, true, (31459/100000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (31459/100000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨49, true, (200931/500000)⟩, ⟨68, true, (189839/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (94601/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 59, [65, 88, 7], ⟨126, false, (309823/500000)⟩⟩, ⟨.polynomial 66, [89, 10, 76], ⟨247, true, (280501/1000000)⟩⟩, ⟨.polynomial 33, [83, 10, 6], ⟨357, true, (37319/125000)⟩⟩, ⟨.polynomial 34, [83, 11, 76], ⟨136, true, (289409/1000000)⟩⟩, ⟨.polynomial 60, [8, 46, 76], ⟨578, true, (300943/1000000)⟩⟩, ⟨.polynomial 35, [5, 38], ⟨15, true, (16783/100000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (16783/100000)⟩⟩, ⟨.polynomial 38, [33], ⟨345, false, (298163/1000000)⟩⟩]
def state26 : List Endpoint := [⟨345, false, (298163/1000000)⟩, ⟨13, true, (16783/100000)⟩, ⟨15, true, (16783/100000)⟩, ⟨578, true, (300943/1000000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨357, true, (37319/125000)⟩, ⟨247, true, (280501/1000000)⟩, ⟨126, false, (309823/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [79, 96, 104, 43, 10, 35], ⟨469, true, (147753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [79, 90, 10, 25, 79], ⟨36, false, (61919/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [80, 91, 11, 26, 3, 71], ⟨136, false, (59693/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [81, 92, 12, 27, 5, 37], ⟨156, true, (62133/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [82, 93, 13, 28, 105, 23], ⟨568, true, (26457/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 0, 16, 14, 111, 35, 103], ⟨236, true, (72071/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [81, 9, 27, 108, 84, 25], ⟨357, false, (140547/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [74, 88, 106, 29, 38, 94, 93], ⟨457, true, (133497/1000000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (133497/1000000)⟩, ⟨357, false, (140547/250000)⟩, ⟨236, true, (72071/500000)⟩, ⟨568, true, (26457/250000)⟩, ⟨156, true, (62133/250000)⟩, ⟨136, false, (59693/125000)⟩, ⟨36, false, (61919/125000)⟩, ⟨469, true, (147753/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨457, true, (133497/1000000)⟩, ⟨357, false, (140547/250000)⟩, ⟨236, true, (72071/500000)⟩, ⟨568, true, (26457/250000)⟩, ⟨156, true, (62133/250000)⟩, ⟨136, false, (59693/125000)⟩, ⟨36, false, (61919/125000)⟩, ⟨469, true, (147753/1000000)⟩, ⟨345, false, (298163/1000000)⟩, ⟨13, true, (16783/100000)⟩, ⟨15, true, (16783/100000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨357, true, (37319/125000)⟩, ⟨247, true, (280501/1000000)⟩, ⟨126, false, (309823/500000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (94601/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨129, true, (24449/250000)⟩, ⟨478, true, (7889/25000)⟩, ⟨259, true, (64337/200000)⟩, ⟨24, true, (46063/125000)⟩, ⟨249, true, (694371/1000000)⟩, ⟨35, true, (175619/250000)⟩, ⟨147, true, (33339/200000)⟩, ⟨346, true, (57153/500000)⟩, ⟨479, true, (97761/500000)⟩, ⟨127, true, (104867/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 31, 35, 37, 41, 43, 44, 45, 48, 52, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [40, 30, 33, 13, 26, 51, 49], ⟨579, true, (34123/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [40, 33, 61, 14, 65, 25], ⟨127, true, (104933/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 50, 23, 0, 30, 24, 9], ⟨479, true, (195821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 22, 14, 34, 76, 30, 75], ⟨26, true, (5749/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [40, 8, 15, 60, 33, 13], ⟨36, true, (249757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [41, 9, 16, 61, 50, 15], ⟨56, false, (238139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [42, 10, 17, 62, 65, 64], ⟨346, true, (7151/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [43, 25, 62, 19, 15, 42], ⟨457, false, (54331/200000)⟩⟩]
def state28 : List Endpoint := [⟨457, false, (54331/200000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨36, true, (249757/1000000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (195821/1000000)⟩, ⟨127, true, (104933/1000000)⟩, ⟨579, true, (34123/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 24, 28, 64, 65, 60, 33], ⟨468, true, (129817/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 57, 29, 64, 67, 28], ⟨147, true, (167063/1000000)⟩⟩, ⟨.polynomial 0, [76, 30], ⟨35, true, (703259/1000000)⟩⟩, ⟨.polynomial 39, [61, 28], ⟨249, true, (694451/1000000)⟩⟩, ⟨.polynomial 40, [28, 60], ⟨135, true, (701993/1000000)⟩⟩, ⟨.polynomial 62, [9, 84, 76], ⟨24, true, (23123/62500)⟩⟩, ⟨.polynomial 41, [9, 85, 7], ⟨34, true, (457173/1000000)⟩⟩, ⟨.polynomial 42, [85, 84, 15], ⟨45, true, (319497/1000000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (319497/1000000)⟩, ⟨34, true, (457173/1000000)⟩, ⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (694451/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [18, 78, 72], ⟨235, true, (165071/500000)⟩⟩, ⟨.polynomial 46, [78, 77, 16], ⟨259, true, (80623/250000)⟩⟩, ⟨.polynomial 63, [16, 39, 66], ⟨126, true, (146217/500000)⟩⟩, ⟨.polynomial 47, [69, 10, 66], ⟨478, true, (315817/1000000)⟩⟩, ⟨.polynomial 48, [36, 23, 67], ⟨578, true, (300971/1000000)⟩⟩, ⟨.polynomial 8, [94, 44, 10, 86, 62], ⟨38, true, (12369/125000)⟩⟩, ⟨.polynomial 9, [11, 33, 31, 78, 58], ⟨36, true, (7813/31250)⟩⟩, ⟨.polynomial 12, [95, 45, 90, 87, 67], ⟨129, true, (48899/500000)⟩⟩]
def state30 : List Endpoint := [⟨129, true, (48899/500000)⟩, ⟨36, true, (7813/31250)⟩, ⟨38, true, (12369/125000)⟩, ⟨578, true, (300971/1000000)⟩, ⟨478, true, (315817/1000000)⟩, ⟨126, true, (146217/500000)⟩, ⟨259, true, (80623/250000)⟩, ⟨235, true, (165071/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 52, [94, 42, 93, 14, 16], ⟨17, true, (16137/125000)⟩⟩, ⟨.polynomial 53, [95, 4, 94, 5, 17], ⟨78, true, (105577/500000)⟩⟩, ⟨.polynomial 54, [96, 25, 95, 23, 18], ⟨79, true, (56883/500000)⟩⟩, ⟨.polynomial 16, [5, 79, 95, 84, 70], ⟨358, true, (19587/200000)⟩⟩, ⟨.polynomial 17, [16, 77, 4, 79, 66], ⟨149, true, (97849/1000000)⟩⟩, ⟨.polynomial 64, [10, 99, 77, 15, 27, 100, 73], ⟨267, true, (94771/1000000)⟩⟩, ⟨.polynomial 55, [41, 100, 78, 15, 85, 101, 74], ⟨367, true, (20739/200000)⟩⟩, ⟨.polynomial 65, [79, 90, 81, 18, 21, 87, 32], ⟨146, true, (82097/500000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨79, true, (56883/500000)⟩, ⟨78, true, (105577/500000)⟩, ⟨17, true, (16137/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨79, true, (56883/500000)⟩, ⟨78, true, (105577/500000)⟩, ⟨17, true, (16137/125000)⟩, ⟨129, true, (48899/500000)⟩, ⟨36, true, (7813/31250)⟩, ⟨478, true, (315817/1000000)⟩, ⟨259, true, (80623/250000)⟩, ⟨235, true, (165071/500000)⟩, ⟨45, true, (319497/1000000)⟩, ⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (694451/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩, ⟨457, false, (54331/200000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (195821/1000000)⟩, ⟨127, true, (104933/1000000)⟩, ⟨568, true, (26457/250000)⟩, ⟨36, false, (61919/125000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 35, 38, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [17, 43, 51, 7, 28, 50, 27], ⟨157, true, (3287/15625)⟩⟩, ⟨.polynomial 24, [4, 3, 9, 46, 17, 44, 36], ⟨679, true, (94641/1000000)⟩⟩, ⟨.polynomial 25, [56, 45, 51, 3, 17, 47, 34], ⟨567, true, (511/5000)⟩⟩, ⟨.polynomial 56, [16, 45, 67, 22, 68, 29, 23], ⟨68, true, (3801/20000)⟩⟩, ⟨.polynomial 29, [69, 9, 28], ⟨49, true, (402587/1000000)⟩⟩, ⟨.polynomial 30, [69, 66, 2], ⟨56, true, (1441/5000)⟩⟩, ⟨.polynomial 58, [13, 67, 49], ⟨16, true, (39387/125000)⟩⟩, ⟨.polynomial 59, [42, 65, 7], ⟨126, false, (619301/1000000)⟩⟩]
def state32 : List Endpoint := [⟨126, false, (619301/1000000)⟩, ⟨16, true, (39387/125000)⟩, ⟨56, true, (1441/5000)⟩, ⟨49, true, (402587/1000000)⟩, ⟨68, true, (3801/20000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (94641/1000000)⟩, ⟨157, true, (3287/15625)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [66, 10, 53], ⟨247, true, (280771/1000000)⟩⟩, ⟨.polynomial 33, [60, 10, 6], ⟨357, true, (59779/200000)⟩⟩, ⟨.polynomial 34, [60, 11, 53], ⟨136, true, (57939/200000)⟩⟩, ⟨.polynomial 60, [8, 37, 53], ⟨578, true, (75257/250000)⟩⟩, ⟨.polynomial 35, [5, 34], ⟨15, true, (42099/250000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (42099/250000)⟩⟩, ⟨.polynomial 38, [29], ⟨345, false, (298007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 73, 81, 38, 10, 31], ⟨469, true, (147861/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (147861/1000000)⟩, ⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨15, true, (42099/250000)⟩, ⟨578, true, (75257/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨247, true, (280771/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [56, 67, 10, 25, 56], ⟨36, false, (99059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 68, 11, 26, 3, 48], ⟨136, false, (477427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [58, 69, 12, 27, 5, 33], ⟨156, true, (248689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [59, 70, 13, 28, 82, 23], ⟨568, true, (52919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 0, 16, 14, 88, 32, 80], ⟨236, true, (144419/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [58, 9, 27, 85, 61, 25], ⟨357, false, (561949/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [51, 65, 83, 29, 35, 71, 70], ⟨457, true, (133513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 41, 48, 14, 34, 69, 67], ⟨579, true, (68371/500000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (68371/500000)⟩, ⟨457, true, (133513/1000000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨236, true, (144419/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨156, true, (248689/1000000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [58, 48, 79, 15, 83, 32], ⟨127, true, (26241/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 68, 27, 0, 41, 28, 9], ⟨479, true, (48979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 26, 15, 47, 94, 40, 93], ⟨26, true, (92271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [58, 8, 16, 78, 44, 13], ⟨36, true, (50061/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [59, 9, 17, 79, 68, 15], ⟨56, false, (118983/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [60, 10, 18, 80, 83, 82], ⟨346, true, (114457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [61, 29, 80, 20, 15, 60], ⟨457, false, (135807/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 28, 32, 82, 83, 78, 41], ⟨468, true, (1039/8000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (1039/8000)⟩, ⟨457, false, (135807/500000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨56, false, (118983/250000)⟩, ⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (48979/250000)⟩, ⟨127, true, (26241/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨468, true, (1039/8000)⟩, ⟨457, false, (135807/500000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨56, false, (118983/250000)⟩, ⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (48979/250000)⟩, ⟨127, true, (26241/250000)⟩, ⟨579, true, (68371/500000)⟩, ⟨457, true, (133513/1000000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨236, true, (144419/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩, ⟨13, true, (42099/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨56, true, (1441/5000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (94641/1000000)⟩, ⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 21, 26, 29, 30, 31, 32, 33, 34, 35, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 40, 22, 47, 50, 21], ⟨147, true, (167171/1000000)⟩⟩, ⟨.polynomial 0, [59, 23], ⟨35, true, (140709/200000)⟩⟩, ⟨.polynomial 39, [44, 21], ⟨249, true, (694491/1000000)⟩⟩, ⟨.polynomial 40, [21, 43], ⟨135, true, (14041/20000)⟩⟩, ⟨.polynomial 62, [9, 67, 59], ⟨24, true, (185271/500000)⟩⟩, ⟨.polynomial 41, [9, 68, 7], ⟨34, true, (228881/500000)⟩⟩, ⟨.polynomial 42, [68, 67, 15], ⟨45, true, (319513/1000000)⟩⟩, ⟨.polynomial 45, [18, 61, 55], ⟨235, true, (330419/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (330419/1000000)⟩, ⟨45, true, (319513/1000000)⟩, ⟨34, true, (228881/500000)⟩, ⟨24, true, (185271/500000)⟩, ⟨135, true, (14041/20000)⟩, ⟨249, true, (694491/1000000)⟩, ⟨35, true, (140709/200000)⟩, ⟨147, true, (167171/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [61, 60, 16], ⟨259, true, (161371/500000)⟩⟩, ⟨.polynomial 63, [16, 32, 49], ⟨126, true, (58547/200000)⟩⟩, ⟨.polynomial 47, [52, 10, 49], ⟨478, true, (2527/8000)⟩⟩, ⟨.polynomial 48, [29, 23, 50], ⟨578, true, (150519/500000)⟩⟩, ⟨.polynomial 8, [77, 37, 10, 69, 45], ⟨38, true, (98989/1000000)⟩⟩, ⟨.polynomial 9, [11, 29, 28, 61, 41], ⟨36, true, (313/1250)⟩⟩, ⟨.polynomial 12, [78, 38, 73, 70, 50], ⟨129, true, (97799/1000000)⟩⟩, ⟨.polynomial 52, [77, 35, 76, 14, 16], ⟨17, true, (32317/250000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (32317/250000)⟩, ⟨129, true, (97799/1000000)⟩, ⟨36, true, (313/1250)⟩, ⟨38, true, (98989/1000000)⟩, ⟨578, true, (150519/500000)⟩, ⟨478, true, (2527/8000)⟩, ⟨126, true, (58547/200000)⟩, ⟨259, true, (161371/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [78, 4, 77, 5, 17], ⟨78, true, (211229/1000000)⟩⟩, ⟨.polynomial 54, [79, 25, 78, 23, 18], ⟨79, true, (113901/1000000)⟩⟩, ⟨.polynomial 16, [5, 62, 78, 67, 53], ⟨358, true, (4897/50000)⟩⟩, ⟨.polynomial 17, [16, 60, 4, 62, 49], ⟨149, true, (48927/500000)⟩⟩, ⟨.polynomial 64, [10, 82, 60, 15, 27, 83, 56], ⟨267, true, (94883/1000000)⟩⟩, ⟨.polynomial 55, [37, 83, 61, 15, 68, 84, 57], ⟨367, true, (103803/1000000)⟩⟩, ⟨.polynomial 65, [62, 73, 64, 18, 21, 70, 32], ⟨146, true, (164291/1000000)⟩⟩, ⟨.polynomial 22, [21, 63, 71, 7, 40, 70, 37], ⟨157, true, (210489/1000000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨79, true, (113901/1000000)⟩, ⟨78, true, (211229/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [4, 3, 9, 66, 21, 64, 56], ⟨679, true, (47329/500000)⟩⟩, ⟨.polynomial 25, [76, 65, 71, 3, 21, 67, 54], ⟨567, true, (51111/500000)⟩⟩, ⟨.polynomial 56, [19, 65, 87, 26, 88, 38, 27], ⟨68, true, (47527/250000)⟩⟩, ⟨.polynomial 29, [89, 9, 33], ⟨49, true, (402817/1000000)⟩⟩, ⟨.polynomial 30, [89, 86, 2], ⟨56, true, (144111/500000)⟩⟩, ⟨.polynomial 58, [13, 87, 69], ⟨16, true, (78817/250000)⟩⟩, ⟨.polynomial 59, [62, 85, 7], ⟨126, false, (154801/250000)⟩⟩, ⟨.polynomial 66, [86, 10, 73], ⟨247, true, (280883/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (280883/1000000)⟩, ⟨126, false, (154801/250000)⟩, ⟨16, true, (78817/250000)⟩, ⟨56, true, (144111/500000)⟩, ⟨49, true, (402817/1000000)⟩, ⟨68, true, (47527/250000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (47329/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [80, 10, 6], ⟨357, true, (11961/40000)⟩⟩, ⟨.polynomial 34, [80, 11, 73], ⟨136, true, (289803/1000000)⟩⟩, ⟨.polynomial 60, [8, 46, 73], ⟨578, true, (15053/50000)⟩⟩, ⟨.polynomial 35, [5, 38], ⟨15, true, (33719/200000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (33719/200000)⟩⟩, ⟨.polynomial 38, [33], ⟨345, false, (5959/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [76, 93, 101, 43, 10, 35], ⟨469, true, (73949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [76, 87, 10, 25, 76], ⟨36, false, (495273/1000000)⟩⟩]
def state40 : List Endpoint := [⟨36, false, (495273/1000000)⟩, ⟨469, true, (73949/500000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨15, true, (33719/200000)⟩, ⟨578, true, (15053/50000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨357, true, (11961/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 88, 11, 26, 3, 68], ⟨136, false, (59673/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [78, 89, 12, 27, 5, 37], ⟨156, true, (248747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [79, 90, 13, 28, 102, 23], ⟨568, true, (52921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 0, 16, 14, 108, 35, 100], ⟨236, true, (28899/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [78, 9, 27, 105, 81, 25], ⟨357, false, (280937/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [71, 85, 103, 29, 38, 91, 90], ⟨457, true, (26703/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 45, 53, 14, 37, 89, 87], ⟨579, true, (136817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [78, 53, 99, 15, 103, 32], ⟨127, true, (104977/1000000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (104977/1000000)⟩, ⟨579, true, (136817/1000000)⟩, ⟨457, true, (26703/200000)⟩, ⟨357, false, (280937/500000)⟩, ⟨236, true, (28899/200000)⟩, ⟨568, true, (52921/500000)⟩, ⟨156, true, (248747/1000000)⟩, ⟨136, false, (59673/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, true, (104977/1000000)⟩, ⟨579, true, (136817/1000000)⟩, ⟨457, true, (26703/200000)⟩, ⟨357, false, (280937/500000)⟩, ⟨236, true, (28899/200000)⟩, ⟨568, true, (52921/500000)⟩, ⟨156, true, (248747/1000000)⟩, ⟨136, false, (59673/125000)⟩, ⟨36, false, (495273/1000000)⟩, ⟨469, true, (73949/500000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨15, true, (33719/200000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨357, true, (11961/40000)⟩, ⟨126, false, (154801/250000)⟩, ⟨56, true, (144111/500000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (47329/500000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨478, true, (2527/8000)⟩, ⟨24, true, (185271/500000)⟩, ⟨249, true, (694491/1000000)⟩, ⟨35, true, (140709/200000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 37, 43, 45, 46, 50, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 44, 22, 0, 27, 23, 9], ⟨479, true, (48987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [34, 21, 14, 30, 69, 27, 68], ⟨26, true, (92383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [34, 8, 15, 54, 30, 13], ⟨36, true, (62627/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [35, 9, 16, 55, 44, 15], ⟨56, false, (475803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [36, 10, 17, 56, 59, 58], ⟨346, true, (14309/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [37, 24, 56, 19, 15, 36], ⟨457, false, (271599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [9, 23, 27, 58, 59, 54, 31], ⟨468, true, (129889/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 51, 28, 58, 61, 27], ⟨147, true, (33441/200000)⟩⟩]
def state42 : List Endpoint := [⟨147, true, (33441/200000)⟩, ⟨468, true, (129889/1000000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨36, true, (62627/250000)⟩, ⟨26, true, (92383/500000)⟩, ⟨479, true, (48987/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [69, 29], ⟨35, true, (703653/1000000)⟩⟩, ⟨.polynomial 39, [55, 27], ⟨249, true, (173627/250000)⟩⟩, ⟨.polynomial 40, [27, 54], ⟨135, true, (87759/125000)⟩⟩, ⟨.polynomial 62, [9, 77, 69], ⟨24, true, (185383/500000)⟩⟩, ⟨.polynomial 41, [9, 78, 7], ⟨34, true, (22899/50000)⟩⟩, ⟨.polynomial 42, [78, 77, 15], ⟨45, true, (63903/200000)⟩⟩, ⟨.polynomial 45, [18, 71, 66], ⟨235, true, (66099/200000)⟩⟩, ⟨.polynomial 63, [15, 37, 59], ⟨126, true, (14643/50000)⟩⟩]
def state43 : List Endpoint := [⟨126, true, (14643/50000)⟩, ⟨235, true, (66099/200000)⟩, ⟨45, true, (63903/200000)⟩, ⟨34, true, (22899/50000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩, ⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [62, 9, 59], ⟨478, true, (315889/1000000)⟩⟩, ⟨.polynomial 48, [34, 22, 60], ⟨578, true, (37633/125000)⟩⟩, ⟨.polynomial 8, [86, 42, 9, 78, 55], ⟨38, true, (99003/1000000)⟩⟩, ⟨.polynomial 9, [10, 32, 30, 71, 51], ⟨36, true, (250543/1000000)⟩⟩, ⟨.polynomial 12, [87, 43, 82, 79, 60], ⟨129, true, (489/5000)⟩⟩, ⟨.polynomial 52, [86, 40, 85, 13, 15], ⟨17, true, (8083/62500)⟩⟩, ⟨.polynomial 53, [87, 4, 86, 5, 16], ⟨78, true, (105627/500000)⟩⟩, ⟨.polynomial 54, [88, 24, 87, 22, 17], ⟨79, true, (14243/125000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (14243/125000)⟩, ⟨78, true, (105627/500000)⟩, ⟨17, true, (8083/62500)⟩, ⟨129, true, (489/5000)⟩, ⟨36, true, (250543/1000000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨578, true, (37633/125000)⟩, ⟨478, true, (315889/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 16, [5, 72, 87, 77, 63], ⟨358, true, (48971/500000)⟩⟩, ⟨.polynomial 17, [15, 70, 4, 72, 59], ⟨149, true, (1529/15625)⟩⟩, ⟨.polynomial 64, [10, 91, 70, 14, 26, 92, 66], ⟨267, true, (5933/62500)⟩⟩, ⟨.polynomial 55, [40, 92, 71, 14, 78, 93, 67], ⟨367, true, (103843/1000000)⟩⟩, ⟨.polynomial 65, [72, 83, 74, 17, 20, 80, 31], ⟨146, true, (82161/500000)⟩⟩, ⟨.polynomial 22, [20, 73, 81, 7, 45, 80, 37], ⟨157, true, (105267/500000)⟩⟩, ⟨.polynomial 24, [4, 3, 9, 76, 20, 74, 66], ⟨679, true, (18933/200000)⟩⟩, ⟨.polynomial 25, [86, 75, 81, 3, 20, 77, 64], ⟨567, true, (102229/1000000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (102229/1000000)⟩, ⟨679, true, (18933/200000)⟩, ⟨157, true, (105267/500000)⟩, ⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨267, true, (5933/62500)⟩, ⟨149, true, (1529/15625)⟩, ⟨358, true, (48971/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨567, true, (102229/1000000)⟩, ⟨679, true, (18933/200000)⟩, ⟨157, true, (105267/500000)⟩, ⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨267, true, (5933/62500)⟩, ⟨149, true, (1529/15625)⟩, ⟨358, true, (48971/500000)⟩, ⟨79, true, (14243/125000)⟩, ⟨78, true, (105627/500000)⟩, ⟨17, true, (8083/62500)⟩, ⟨129, true, (489/5000)⟩, ⟨36, true, (250543/1000000)⟩, ⟨478, true, (315889/1000000)⟩, ⟨235, true, (66099/200000)⟩, ⟨45, true, (63903/200000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩, ⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨468, true, (129889/1000000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨26, true, (92383/500000)⟩, ⟨479, true, (48987/250000)⟩, ⟨568, true, (52921/500000)⟩, ⟨16, false, (294981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 37, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [15, 40, 60, 20, 61, 26, 21], ⟨68, true, (1521/8000)⟩⟩, ⟨.polynomial 29, [62, 9, 26], ⟨49, true, (100723/250000)⟩⟩, ⟨.polynomial 30, [62, 60, 2], ⟨56, true, (288229/1000000)⟩⟩, ⟨.polynomial 58, [13, 61, 44], ⟨16, true, (4927/15625)⟩⟩, ⟨.polynomial 59, [37, 59, 7], ⟨126, false, (619173/1000000)⟩⟩, ⟨.polynomial 66, [60, 10, 48], ⟨247, true, (8779/31250)⟩⟩, ⟨.polynomial 33, [55, 10, 6], ⟨357, true, (4673/15625)⟩⟩, ⟨.polynomial 34, [55, 11, 48], ⟨136, true, (289843/1000000)⟩⟩]
def state46 : List Endpoint := [⟨136, true, (289843/1000000)⟩, ⟨357, true, (4673/15625)⟩, ⟨247, true, (8779/31250)⟩, ⟨126, false, (619173/1000000)⟩, ⟨16, true, (4927/15625)⟩, ⟨56, true, (288229/1000000)⟩, ⟨49, true, (100723/250000)⟩, ⟨68, true, (1521/8000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 60, [8, 34, 48], ⟨578, true, (301071/1000000)⟩⟩, ⟨.polynomial 35, [5, 32], ⟨15, true, (168667/1000000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (168667/1000000)⟩⟩, ⟨.polynomial 38, [28], ⟨345, false, (37241/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [51, 67, 74, 36, 10, 30], ⟨469, true, (14791/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [51, 62, 10, 25, 51], ⟨36, false, (247633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [52, 63, 11, 26, 3, 43], ⟨136, false, (477369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [53, 64, 12, 27, 5, 32], ⟨156, true, (248767/1000000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (248767/1000000)⟩, ⟨136, false, (477369/1000000)⟩, ⟨36, false, (247633/500000)⟩, ⟨469, true, (14791/100000)⟩, ⟨345, false, (37241/125000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨15, true, (168667/1000000)⟩, ⟨578, true, (301071/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [54, 65, 13, 28, 75, 23], ⟨568, true, (26461/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 0, 16, 14, 81, 31, 74], ⟨236, true, (36129/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [53, 9, 27, 78, 56, 25], ⟨357, false, (70231/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [46, 60, 77, 29, 34, 66, 65], ⟨457, true, (33379/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 45, 73, 14, 76, 31], ⟨127, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 62, 26, 0, 39, 27, 8], ⟨479, true, (4899/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 25, 14, 44, 86, 38, 85], ⟨26, true, (46213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 7, 15, 72, 42, 12], ⟨36, true, (250583/1000000)⟩⟩]
def state48 : List Endpoint := [⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩, ⟨479, true, (4899/25000)⟩, ⟨127, true, (52491/500000)⟩, ⟨457, true, (33379/250000)⟩, ⟨357, false, (70231/125000)⟩, ⟨236, true, (36129/250000)⟩, ⟨568, true, (26461/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [53, 8, 16, 73, 62, 14], ⟨56, false, (95151/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [54, 9, 17, 74, 77, 76], ⟨346, true, (57239/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [55, 28, 74, 19, 14, 54], ⟨457, false, (135797/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 27, 31, 76, 77, 72, 40], ⟨468, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 69, 32, 76, 79, 31], ⟨147, true, (10451/62500)⟩⟩, ⟨.polynomial 0, [87, 33], ⟨35, true, (703693/1000000)⟩⟩, ⟨.polynomial 39, [73, 31], ⟨249, true, (138903/200000)⟩⟩, ⟨.polynomial 40, [31, 72], ⟨135, true, (702079/1000000)⟩⟩]
def state49 : List Endpoint := [⟨135, true, (702079/1000000)⟩, ⟨249, true, (138903/200000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨147, true, (10451/62500)⟩, ⟨468, true, (129893/1000000)⟩, ⟨457, false, (135797/500000)⟩, ⟨346, true, (57239/500000)⟩, ⟨56, false, (95151/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨135, true, (702079/1000000)⟩, ⟨249, true, (138903/200000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨147, true, (10451/62500)⟩, ⟨468, true, (129893/1000000)⟩, ⟨457, false, (135797/500000)⟩, ⟨346, true, (57239/500000)⟩, ⟨56, false, (95151/200000)⟩, ⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩, ⟨479, true, (4899/25000)⟩, ⟨127, true, (52491/500000)⟩, ⟨457, true, (33379/250000)⟩, ⟨357, false, (70231/125000)⟩, ⟨236, true, (36129/250000)⟩, ⟨568, true, (26461/250000)⟩, ⟨36, false, (247633/500000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨56, true, (288229/1000000)⟩, ⟨567, true, (102229/1000000)⟩, ⟨157, true, (105267/500000)⟩, ⟨267, true, (5933/62500)⟩, ⟨358, true, (48971/500000)⟩, ⟨129, true, (489/5000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 24, 29, 32, 34, 37, 39, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 62, [9, 57, 50], ⟨24, true, (92713/250000)⟩⟩, ⟨.polynomial 41, [9, 58, 7], ⟨34, true, (458061/1000000)⟩⟩, ⟨.polynomial 42, [58, 57, 14], ⟨45, true, (79879/250000)⟩⟩, ⟨.polynomial 45, [17, 52, 47], ⟨235, true, (82629/250000)⟩⟩, ⟨.polynomial 63, [15, 26, 41], ⟨126, true, (29291/100000)⟩⟩, ⟨.polynomial 47, [44, 9, 41], ⟨478, true, (315893/1000000)⟩⟩, ⟨.polynomial 48, [26, 21, 42], ⟨578, true, (301073/1000000)⟩⟩, ⟨.polynomial 9, [9, 25, 24, 51, 33], ⟨36, true, (62649/250000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (62649/250000)⟩, ⟨578, true, (301073/1000000)⟩, ⟨478, true, (315893/1000000)⟩, ⟨126, true, (29291/100000)⟩, ⟨235, true, (82629/250000)⟩, ⟨45, true, (79879/250000)⟩, ⟨34, true, (458061/1000000)⟩, ⟨24, true, (92713/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [64, 29, 63, 11, 13], ⟨17, true, (2587/20000)⟩⟩, ⟨.polynomial 53, [65, 2, 64, 3, 14], ⟨78, true, (211263/1000000)⟩⟩, ⟨.polynomial 17, [11, 48, 34, 50, 38], ⟨149, true, (97857/1000000)⟩⟩, ⟨.polynomial 64, [6, 67, 48, 10, 22, 68, 45], ⟨267, true, (18989/200000)⟩⟩, ⟨.polynomial 55, [30, 68, 49, 10, 55, 69, 46], ⟨367, true, (51929/500000)⟩⟩, ⟨.polynomial 65, [50, 60, 52, 13, 16, 57, 26], ⟨146, true, (164333/1000000)⟩⟩, ⟨.polynomial 22, [16, 51, 58, 5, 33, 57, 30], ⟨157, true, (4211/20000)⟩⟩, ⟨.polynomial 24, [4, 3, 39, 54, 16, 52, 45], ⟨679, true, (23667/250000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (23667/250000)⟩, ⟨157, true, (4211/20000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨367, true, (51929/500000)⟩, ⟨267, true, (18989/200000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨78, true, (211263/1000000)⟩, ⟨17, true, (2587/20000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [63, 53, 58, 3, 16, 55, 43], ⟨567, true, (12779/125000)⟩⟩, ⟨.polynomial 56, [14, 53, 72, 21, 73, 32, 22], ⟨68, true, (190131/1000000)⟩⟩, ⟨.polynomial 30, [73, 71, 1], ⟨56, true, (36029/125000)⟩⟩, ⟨.polynomial 58, [10, 72, 56], ⟨16, true, (6307/20000)⟩⟩, ⟨.polynomial 66, [70, 8, 59], ⟨247, true, (56189/200000)⟩⟩, ⟨.polynomial 33, [65, 8, 4], ⟨357, true, (29909/100000)⟩⟩, ⟨.polynomial 34, [65, 9, 59], ⟨136, true, (144929/500000)⟩⟩, ⟨.polynomial 60, [6, 38, 59], ⟨578, true, (75269/250000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (75269/250000)⟩, ⟨136, true, (144929/500000)⟩, ⟨357, true, (29909/100000)⟩, ⟨247, true, (56189/200000)⟩, ⟨16, true, (6307/20000)⟩, ⟨56, true, (36029/125000)⟩, ⟨68, true, (190131/1000000)⟩, ⟨567, true, (12779/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 35, [4, 31], ⟨15, true, (168693/1000000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (168693/1000000)⟩⟩, ⟨.polynomial 38, [26], ⟨345, false, (297921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [62, 71, 8, 19, 62], ⟨36, false, (495263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [63, 72, 9, 20, 2, 54], ⟨136, false, (477363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [64, 73, 10, 21, 4, 29], ⟨156, true, (9951/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 45, 12, 11, 89, 26, 82], ⟨236, true, (72261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [63, 7, 21, 86, 66, 54], ⟨357, false, (561839/1000000)⟩⟩]
def state53 : List Endpoint := [⟨357, false, (561839/1000000)⟩, ⟨236, true, (72261/500000)⟩, ⟨156, true, (9951/40000)⟩, ⟨136, false, (477363/1000000)⟩, ⟨36, false, (495263/1000000)⟩, ⟨345, false, (297921/1000000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨15, true, (168693/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [61, 42, 80, 11, 83, 56], ⟨127, true, (13123/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 19, 10, 39, 92, 32, 91], ⟨26, true, (92443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 4, 11, 78, 36, 8], ⟨36, true, (250611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [61, 5, 12, 79, 70, 10], ⟨56, false, (475737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [62, 6, 13, 80, 83, 82], ⟨346, true, (1431/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [63, 22, 80, 15, 10, 62], ⟨457, false, (33949/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [6, 21, 25, 82, 83, 79, 32], ⟨468, true, (64947/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 76, 26, 82, 85, 25], ⟨147, true, (8361/50000)⟩⟩]
def state54 : List Endpoint := [⟨147, true, (8361/50000)⟩, ⟨468, true, (64947/500000)⟩, ⟨457, false, (33949/125000)⟩, ⟨346, true, (1431/12500)⟩, ⟨56, false, (475737/1000000)⟩, ⟨36, true, (250611/1000000)⟩, ⟨26, true, (92443/500000)⟩, ⟨127, true, (13123/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨147, true, (8361/50000)⟩, ⟨468, true, (64947/500000)⟩, ⟨457, false, (33949/125000)⟩, ⟨346, true, (1431/12500)⟩, ⟨56, false, (475737/1000000)⟩, ⟨36, true, (250611/1000000)⟩, ⟨26, true, (92443/500000)⟩, ⟨127, true, (13123/125000)⟩, ⟨357, false, (561839/1000000)⟩, ⟨236, true, (72261/500000)⟩, ⟨36, false, (495263/1000000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨578, true, (75269/250000)⟩, ⟨136, true, (144929/500000)⟩, ⟨56, true, (36029/125000)⟩, ⟨567, true, (12779/125000)⟩, ⟨679, true, (23667/250000)⟩, ⟨157, true, (4211/20000)⟩, ⟨367, true, (51929/500000)⟩, ⟨267, true, (18989/200000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨45, true, (79879/250000)⟩, ⟨568, true, (26461/250000)⟩, ⟨358, true, (48971/500000)⟩, ⟨129, true, (489/5000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 16, 17, 21, 23, 24, 25, 27, 28, 29, 37, 55, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 0, [49, 18], ⟨35, true, (175927/250000)⟩⟩, ⟨.polynomial 39, [38, 17], ⟨249, true, (347259/500000)⟩⟩, ⟨.polynomial 40, [17, 37], ⟨135, true, (351041/500000)⟩⟩, ⟨.polynomial 62, [9, 56, 50], ⟨24, true, (185443/500000)⟩⟩, ⟨.polynomial 41, [9, 57, 7], ⟨34, true, (458091/1000000)⟩⟩, ⟨.polynomial 45, [14, 51, 46], ⟨235, true, (165261/500000)⟩⟩, ⟨.polynomial 63, [13, 25, 41], ⟨126, true, (292929/1000000)⟩⟩, ⟨.polynomial 47, [44, 8, 41], ⟨478, true, (157947/500000)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (157947/500000)⟩, ⟨126, true, (292929/1000000)⟩, ⟨235, true, (165261/500000)⟩, ⟨34, true, (458091/1000000)⟩, ⟨24, true, (185443/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨249, true, (347259/500000)⟩, ⟨35, true, (175927/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 8, [62, 31, 7, 56, 37], ⟨38, true, (9901/100000)⟩⟩, ⟨.polynomial 9, [8, 22, 20, 50, 35], ⟨36, true, (31327/125000)⟩⟩, ⟨.polynomial 52, [62, 27, 61, 10, 12], ⟨17, true, (64679/500000)⟩⟩, ⟨.polynomial 53, [63, 23, 62, 3, 13], ⟨78, true, (105633/500000)⟩⟩, ⟨.polynomial 16, [3, 50, 62, 54, 43], ⟨358, true, (97943/1000000)⟩⟩, ⟨.polynomial 64, [6, 65, 48, 9, 20, 66, 45], ⟨267, true, (11869/125000)⟩⟩, ⟨.polynomial 55, [27, 66, 49, 9, 54, 67, 46], ⟨367, true, (103863/1000000)⟩⟩, ⟨.polynomial 65, [50, 59, 52, 12, 15, 56, 23], ⟨146, true, (164337/1000000)⟩⟩]
def state56 : List Endpoint := [⟨146, true, (164337/1000000)⟩, ⟨367, true, (103863/1000000)⟩, ⟨267, true, (11869/125000)⟩, ⟨358, true, (97943/1000000)⟩, ⟨78, true, (105633/500000)⟩, ⟨17, true, (64679/500000)⟩, ⟨36, true, (31327/125000)⟩, ⟨38, true, (9901/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [15, 51, 57, 5, 30, 56, 26], ⟨157, true, (52639/250000)⟩⟩, ⟨.polynomial 24, [37, 3, 41, 54, 15, 52, 45], ⟨679, true, (94669/1000000)⟩⟩, ⟨.polynomial 25, [62, 53, 57, 3, 15, 55, 45], ⟨567, true, (102233/1000000)⟩⟩, ⟨.polynomial 56, [40, 53, 70, 20, 71, 41, 21], ⟨68, true, (190133/1000000)⟩⟩, ⟨.polynomial 30, [71, 69, 1], ⟨56, true, (288233/1000000)⟩⟩, ⟨.polynomial 58, [10, 70, 56], ⟨16, true, (157679/500000)⟩⟩, ⟨.polynomial 33, [63, 7, 3], ⟨357, true, (37387/125000)⟩⟩, ⟨.polynomial 34, [63, 8, 58], ⟨136, true, (289863/1000000)⟩⟩]
def state57 : List Endpoint := [⟨136, true, (289863/1000000)⟩, ⟨357, true, (37387/125000)⟩, ⟨16, true, (157679/500000)⟩, ⟨56, true, (288233/1000000)⟩, ⟨68, true, (190133/1000000)⟩, ⟨567, true, (102233/1000000)⟩, ⟨679, true, (94669/1000000)⟩, ⟨157, true, (52639/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨136, true, (289863/1000000)⟩, ⟨357, true, (37387/125000)⟩, ⟨16, true, (157679/500000)⟩, ⟨56, true, (288233/1000000)⟩, ⟨68, true, (190133/1000000)⟩, ⟨567, true, (102233/1000000)⟩, ⟨679, true, (94669/1000000)⟩, ⟨157, true, (52639/250000)⟩, ⟨146, true, (164337/1000000)⟩, ⟨367, true, (103863/1000000)⟩, ⟨358, true, (97943/1000000)⟩, ⟨78, true, (105633/500000)⟩, ⟨36, true, (31327/125000)⟩, ⟨478, true, (157947/500000)⟩, ⟨235, true, (165261/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨35, true, (175927/250000)⟩, ⟨346, true, (1431/12500)⟩, ⟨56, false, (475737/1000000)⟩, ⟨45, true, (79879/250000)⟩, ⟨568, true, (26461/250000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 18, 21, 23, 27, 28, 45, 46, 49, 50, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 60, [5, 20, 27], ⟨578, true, (301077/1000000)⟩⟩, ⟨.polynomial 35, [3, 19], ⟨15, true, (168703/1000000)⟩⟩, ⟨.polynomial 36, [0], ⟨13, true, (168703/1000000)⟩⟩, ⟨.polynomial 38, [18], ⟨345, false, (148959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [30, 38, 7, 16, 30], ⟨36, false, (247631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [31, 39, 8, 17, 2, 27], ⟨136, false, (477361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [32, 40, 9, 18, 4, 21], ⟨156, true, (124389/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [31, 27, 11, 10, 53, 21, 47], ⟨236, true, (36131/250000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (36131/250000)⟩, ⟨156, true, (124389/500000)⟩, ⟨136, false, (477361/1000000)⟩, ⟨36, false, (247631/500000)⟩, ⟨345, false, (148959/500000)⟩, ⟨13, true, (168703/1000000)⟩, ⟨15, true, (168703/1000000)⟩, ⟨578, true, (301077/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [32, 7, 19, 51, 34, 18], ⟨357, false, (140459/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 2, 9, 43, 25, 6], ⟨36, true, (250621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [32, 17, 43, 11, 6, 31], ⟨457, false, (271591/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 16, 20, 45, 46, 42, 24], ⟨468, true, (25979/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 40, 21, 45, 48, 20], ⟨147, true, (83611/500000)⟩⟩, ⟨.polynomial 0, [54, 22], ⟨35, true, (703713/1000000)⟩⟩, ⟨.polynomial 39, [44, 20], ⟨249, true, (694519/1000000)⟩⟩, ⟨.polynomial 40, [20, 43], ⟨135, true, (702083/1000000)⟩⟩]
def state59 : List Endpoint := [⟨135, true, (702083/1000000)⟩, ⟨249, true, (694519/1000000)⟩, ⟨35, true, (703713/1000000)⟩, ⟨147, true, (83611/500000)⟩, ⟨468, true, (25979/200000)⟩, ⟨457, false, (271591/1000000)⟩, ⟨36, true, (250621/1000000)⟩, ⟨357, false, (140459/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 41, [6, 61, 33], ⟨34, true, (458101/1000000)⟩⟩, ⟨.polynomial 45, [9, 56, 51], ⟨235, true, (82631/250000)⟩⟩, ⟨.polynomial 47, [48, 6, 45], ⟨478, true, (63179/200000)⟩⟩, ⟨.polynomial 52, [63, 26, 62, 6, 8], ⟨17, true, (129361/1000000)⟩⟩, ⟨.polynomial 53, [64, 19, 63, 1, 9], ⟨78, true, (211267/1000000)⟩⟩, ⟨.polynomial 55, [21, 65, 49, 4, 54, 66, 46], ⟨367, true, (20773/200000)⟩⟩, ⟨.polynomial 65, [50, 59, 52, 6, 9, 56, 13], ⟨146, true, (82169/500000)⟩⟩, ⟨.polynomial 22, [9, 51, 57, 3, 26, 56, 18], ⟨157, true, (105279/500000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (105279/500000)⟩, ⟨146, true, (82169/500000)⟩, ⟨367, true, (20773/200000)⟩, ⟨78, true, (211267/1000000)⟩, ⟨17, true, (129361/1000000)⟩, ⟨478, true, (63179/200000)⟩, ⟨235, true, (82631/250000)⟩, ⟨34, true, (458101/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨157, true, (105279/500000)⟩, ⟨146, true, (82169/500000)⟩, ⟨367, true, (20773/200000)⟩, ⟨78, true, (211267/1000000)⟩, ⟨17, true, (129361/1000000)⟩, ⟨478, true, (63179/200000)⟩, ⟨235, true, (82631/250000)⟩, ⟨135, true, (702083/1000000)⟩, ⟨249, true, (694519/1000000)⟩, ⟨147, true, (83611/500000)⟩, ⟨468, true, (25979/200000)⟩, ⟨457, false, (271591/1000000)⟩, ⟨45, true, (79879/250000)⟩, ⟨568, true, (26461/250000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 43, 44, 45, 47, 48, 51, 52, 53, 54, 56, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 25, [23, 18, 21, 2, 7, 20, 15], ⟨567, true, (51117/500000)⟩⟩, ⟨.polynomial 56, [13, 18, 29, 11, 30, 14, 12], ⟨68, true, (95067/500000)⟩⟩, ⟨.polynomial 67, [31, 6, 11], ⟨14, true, (389583/1000000)⟩⟩, ⟨.polynomial 68, [33, 1, 13], ⟨48, true, (413029/1000000)⟩⟩, ⟨.polynomial 30, [32, 30, 3], ⟨56, true, (144117/500000)⟩⟩, ⟨.polynomial 58, [9, 31, 23], ⟨16, true, (315361/1000000)⟩⟩, ⟨.polynomial 33, [28, 8, 5], ⟨357, true, (299099/1000000)⟩⟩, ⟨.polynomial 38, [14], ⟨345, false, (297917/1000000)⟩⟩]
def state61 : List Endpoint := [⟨345, false, (297917/1000000)⟩, ⟨357, true, (299099/1000000)⟩, ⟨16, true, (315361/1000000)⟩, ⟨56, true, (144117/500000)⟩, ⟨48, true, (413029/1000000)⟩, ⟨14, true, (389583/1000000)⟩, ⟨68, true, (95067/500000)⟩, ⟨567, true, (51117/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [24, 21, 6, 3, 39, 14, 33], ⟨236, true, (5781/40000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (5781/40000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-413029/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-389583/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-82631/250000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-694519/1000000),[])]
def factor5 : Polynomial := [((-702083/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-5781/40000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-25979/200000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-315361/1000000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-63179/200000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-129361/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-105279/500000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-82169/500000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-83611/500000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-95067/500000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-211267/1000000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-299099/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (413029/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((413029/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨14, true, (389583/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((389583/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (82631/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((82631/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (694519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((694519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (297917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((297917/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (5781/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((5781/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (25979/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((25979/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (315361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((315361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (63179/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((63179/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (129361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((129361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (105279/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((105279/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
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
  · have he := hb (⟨146, true, (82169/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((82169/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (83611/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((83611/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (95067/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((95067/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (211267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((211267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (299099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((299099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((139467/250000),(220/251)), ((274683/500000),(220/251)), ((139467/250000),(220/251)), ((274683/500000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((91919/125000),1), ((31/251),(226307/500000)), ((31/251),(9119/20000)), ((717267/1000000),1)]

def box0 : Box := [((31/251),(7608/15625)), ((31/251),(545971/1000000)), ((32027/62500),(220/251)), ((263119/500000),(220/251)), ((68133/125000),(220/251)), ((13009/25000),(220/251)), ((370523/1000000),(220/251)), ((66599/500000),(370419/500000)), ((31/251),(629483/1000000)), ((265519/1000000),(150001/200000)), ((708457/1000000),1), ((31/251),(231733/500000)), ((31/251),(46931/100000)), ((714119/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(263119/500000)⟩, ⟨0,11,false,(231733/500000)⟩, ⟨1,10,true,(708457/1000000)⟩, ⟨2,0,false,(7608/15625)⟩, ⟨3,1,false,(545971/1000000)⟩, ⟨4,12,false,(46931/100000)⟩, ⟨4,13,true,(714119/1000000)⟩, ⟨5,4,true,(68133/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(7608/15625)), ((31/251),(545971/1000000)), ((32027/62500),(220/251)), ((541681/1000000),(220/251)), ((68133/125000),(220/251)), ((13009/25000),(220/251)), ((104703/250000),(33129/40000)), ((38387/200000),(731343/1000000)), ((42949/250000),(580479/1000000)), ((265519/1000000),(359031/500000)), ((708457/1000000),1), ((31/251),(231733/500000)), ((31/251),(46931/100000)), ((714119/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(541681/1000000)⟩, ⟨7,7,true,(38387/200000)⟩, ⟨8,6,false,(33129/40000)⟩, ⟨9,6,true,(104703/250000)⟩, ⟨10,8,false,(580479/1000000)⟩, ⟨11,8,true,(42949/250000)⟩, ⟨12,9,false,(359031/500000)⟩, ⟨13,7,false,(731343/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(7608/15625)), ((31/251),(545971/1000000)), ((32027/62500),(220/251)), ((541681/1000000),(220/251)), ((68133/125000),(220/251)), ((541681/1000000),(220/251)), ((104703/250000),(156699/200000)), ((313639/1000000),(712157/1000000)), ((43301/200000),(144349/250000)), ((83693/250000),(709273/1000000)), ((708457/1000000),1), ((31/251),(231733/500000)), ((31/251),(46931/100000)), ((714119/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(712157/1000000)⟩, ⟨15,9,false,(709273/1000000)⟩, ⟨16,7,true,(313639/1000000)⟩, ⟨17,9,true,(83693/250000)⟩, ⟨18,8,true,(43301/200000)⟩, ⟨19,6,false,(156699/200000)⟩, ⟨20,8,false,(144349/250000)⟩, ⟨21,5,true,(541681/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(7608/15625)), ((31/251),(545971/1000000)), ((68133/125000),(220/251)), ((273693/500000),(220/251)), ((34657/62500),(220/251)), ((541681/1000000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(712157/1000000)), ((43301/200000),(134121/250000)), ((83693/250000),(709273/1000000)), ((365899/500000),1), ((31/251),(458319/1000000)), ((31/251),(459451/1000000)), ((714119/1000000),1)]
def cutGroup3 : List Cut := [⟨22,2,true,(68133/125000)⟩, ⟨23,6,true,(115879/250000)⟩, ⟨23,8,false,(134121/250000)⟩, ⟨1,10,true,(365899/500000)⟩, ⟨1,11,false,(458319/1000000)⟩, ⟨4,12,false,(459451/1000000)⟩, ⟨5,4,true,(34657/62500)⟩, ⟨6,3,true,(273693/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((34657/62500),(220/251)), ((273693/500000),(220/251)), ((34657/62500),(220/251)), ((273693/500000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(709273/1000000)), ((91919/125000),1), ((31/251),(226307/500000)), ((31/251),(9119/20000)), ((714119/1000000),1)]
def cutGroup4 : List Cut := [⟨9,0,false,(473989/1000000)⟩, ⟨13,7,false,(711587/1000000)⟩, ⟨24,7,false,(13927/20000)⟩, ⟨21,5,true,(273693/500000)⟩, ⟨22,2,true,(34657/62500)⟩, ⟨1,10,true,(91919/125000)⟩, ⟨1,11,false,(226307/500000)⟩, ⟨4,12,false,(9119/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨5,4,true,(139467/250000)⟩, ⟨6,3,true,(274683/500000)⟩, ⟨25,13,true,(717267/1000000)⟩, ⟨26,9,false,(44251/62500)⟩, ⟨21,5,true,(274683/500000)⟩, ⟨22,2,true,(139467/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  exact coordinate_bounds p hbox hs hstate62


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-4967018204081/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((973974380061/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5688873749/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((13495427/196878125))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-24840587415719/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((54220903581/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-561903716571/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2673/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((4642455418549/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((3842243805271/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-794097381/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb15 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((20013180545789/31375000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨136, false, (735721284159/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (167451573/252004000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (20013180545789/31375000000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (20046125795789/31375000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (735721284159/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((735721284159/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (167451573/252004000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((167451573/252004000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (20013180545789/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((20013180545789/31375000000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,5) true (20046125795789/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((20046125795789/31375000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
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
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (-1,[167, 24]), (1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 3) := Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 55, 31], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [14, 55, 31], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [3, 33, 30], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [67, 59, 64, 63, 17], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [67, 43, 65, 47, 10], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [51, 42, 49, 44, 10], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [70, 35, 66, 53, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [67, 35, 3, 38, 8], ⟨36, true, (58041/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 36, 43, 39, 9], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [68, 54, 67, 55, 24], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [66, 41, 65, 42, 23], ⟨156, true, (230777/1000000)⟩⟩, ⟨.polynomial 11, [72, 34, 61, 57, 22], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [47, 30, 39, 2, 12], ⟨147, true, (1309/10000)⟩⟩, ⟨.polynomial 13, [70, 43, 67, 47, 11], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [7, 39, 67, 47, 24], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [58, 35, 3, 39, 19], ⟨149, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨147, true, (1309/10000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (230777/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨346, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 80, 44, 78, 47, 77, 17], ⟨26, true, (123163/1000000)⟩⟩, ⟨.polynomial 17, [49, 66, 45, 71, 48, 68, 14], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 18, [77, 49, 70, 54, 76, 50, 31], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 19, [63, 36, 56, 0, 62, 37, 22], ⟨479, true, (156131/1000000)⟩⟩, ⟨.polynomial 20, [80, 38, 51, 71, 75, 47, 19], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 21, [81, 37, 6, 70, 14, 40, 30], ⟨367, true, (47159/500000)⟩⟩, ⟨.polynomial 22, [6, 60, 10, 44, 65, 40, 28], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [59, 41, 49, 1, 55, 45, 25], ⟨567, true, (100031/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (100031/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨479, true, (156131/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨26, true, (123163/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [37, 16, 55], ⟨56, false, (551331/1000000)⟩⟩, ⟨.polynomial 25, [38, 7, 79], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 26, [83, 80, 12], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [84, 75, 7], ⟨49, true, (342131/1000000)⟩⟩, ⟨.polynomial 28, [82, 77, 4], ⟨56, true, (286031/1000000)⟩⟩, ⟨.polynomial 29, [20, 7, 51], ⟨347, true, (75067/250000)⟩⟩, ⟨.polynomial 30, [61, 8, 6], ⟨357, true, (287349/1000000)⟩⟩, ⟨.polynomial 31, [58, 9, 49], ⟨136, true, (140159/500000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (140159/500000)⟩, ⟨357, true, (287349/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨49, true, (342131/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨56, false, (551331/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 7], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨13, true, (128637/1000000)⟩⟩, ⟨.polynomial 34, [69], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 35, [67], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [51, 81, 94, 19, 97, 42], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [52, 82, 95, 20, 32, 42], ⟨269, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [53, 83, 96, 21, 10, 81], ⟨469, true, (34913/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [52, 70, 10, 31, 52], ⟨36, false, (62183/125000)⟩⟩]
def state4 : List Endpoint := [⟨36, false, (62183/125000)⟩, ⟨469, true, (34913/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [53, 71, 11, 32, 6, 41], ⟨136, false, (96763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [54, 72, 12, 33, 8, 73], ⟨156, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [55, 73, 13, 34, 95, 27], ⟨568, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [56, 12, 97, 25, 16, 79], ⟨457, true, (21561/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [56, 0, 98, 101, 59, 51], ⟨247, false, (290989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 32, 39, 89, 85, 69, 65], ⟨579, true, (60389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [1, 68, 84, 91, 86, 70, 0], ⟨569, true, (127161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [52, 27, 84, 91, 93, 35], ⟨127, true, (1634/15625)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (1634/15625)⟩, ⟨569, true, (127161/1000000)⟩, ⟨579, true, (60389/500000)⟩, ⟨247, false, (290989/500000)⟩, ⟨457, true, (21561/200000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨127, true, (1634/15625)⟩, ⟨569, true, (127161/1000000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨36, false, (62183/125000)⟩, ⟨469, true, (34913/250000)⟩, ⟨269, false, (626307/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨136, true, (140159/500000)⟩, ⟨347, true, (75067/250000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨147, true, (1309/10000)⟩, ⟨346, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 26, 27, 29, 32, 33, 35, 39, 49, 50, 52, 53, 54, 56, 57, 58, 59, 61, 63, 64, 66, 68, 69, 70, 72, 73, 74, 75, 79, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 105, 106, 108, 109, 112] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [8, 38, 51, 0, 55, 22, 6], ⟨479, true, (48263/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [9, 39, 52, 1, 53, 40, 2], ⟨579, true, (126249/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 20, 52, 53, 70, 64, 63], ⟨17, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [30, 24, 16, 28, 12, 13], ⟨456, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [31, 28, 49, 18, 13, 14], ⟨457, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 8, 18, 51, 72, 16], ⟨36, true, (117801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [32, 9, 19, 52, 41, 18], ⟨56, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [33, 10, 20, 53, 56, 55], ⟨346, true, (22627/200000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨36, true, (117801/500000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨17, true, (120619/1000000)⟩, ⟨579, true, (126249/1000000)⟩, ⟨479, true, (48263/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [24, 25, 27, 54, 55, 51, 48], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 47, 28, 54, 57, 30], ⟨147, true, (40201/250000)⟩⟩, ⟨.polynomial 36, [70, 29], ⟨35, true, (86771/125000)⟩⟩, ⟨.polynomial 37, [52, 29], ⟨249, true, (86771/125000)⟩⟩, ⟨.polynomial 38, [29, 50], ⟨135, true, (699881/1000000)⟩⟩, ⟨.polynomial 39, [7, 79, 5], ⟨34, true, (441737/1000000)⟩⟩, ⟨.polynomial 40, [79, 11, 4], ⟨14, true, (374423/1000000)⟩⟩, ⟨.polynomial 41, [12, 75, 53], ⟨16, true, (306619/1000000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (306619/1000000)⟩, ⟨14, true, (374423/1000000)⟩, ⟨34, true, (441737/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [69, 66, 14], ⟨259, true, (312249/1000000)⟩⟩, ⟨.polynomial 43, [58, 8, 54], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 44, [35, 20, 55], ⟨578, true, (74639/250000)⟩⟩, ⟨.polynomial 6, [88, 42, 8, 78, 50], ⟨38, true, (24451/250000)⟩⟩, ⟨.polynomial 7, [9, 33, 31, 66, 46], ⟨36, true, (47131/200000)⟩⟩, ⟨.polynomial 9, [6, 78, 87, 79, 57], ⟨146, true, (36001/250000)⟩⟩, ⟨.polynomial 11, [90, 44, 83, 80, 56], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 12, [71, 61, 68, 1, 27], ⟨147, true, (161083/1000000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (161083/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨146, true, (36001/250000)⟩, ⟨36, true, (47131/200000)⟩, ⟨38, true, (24451/250000)⟩, ⟨578, true, (74639/250000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨259, true, (312249/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [90, 78, 39, 81, 20], ⟨26, true, (169359/1000000)⟩⟩, ⟨.polynomial 46, [90, 45, 89, 1, 20], ⟨17, true, (121579/1000000)⟩⟩, ⟨.polynomial 47, [91, 7, 90, 8, 21], ⟨78, true, (41277/200000)⟩⟩, ⟨.polynomial 48, [92, 25, 91, 26, 22], ⟨79, true, (1357/12500)⟩⟩, ⟨.polynomial 14, [8, 71, 91, 75, 61], ⟨358, true, (48897/500000)⟩⟩, ⟨.polynomial 15, [17, 68, 6, 71, 57], ⟨149, true, (24453/250000)⟩⟩, ⟨.polynomial 49, [43, 95, 68, 16, 75, 96, 64], ⟨367, true, (20133/200000)⟩⟩, ⟨.polynomial 18, [16, 77, 15, 80, 97, 18, 66], ⟨146, true, (157193/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (157193/1000000)⟩, ⟨367, true, (20133/200000)⟩, ⟨149, true, (24453/250000)⟩, ⟨358, true, (48897/500000)⟩, ⟨79, true, (1357/12500)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨26, true, (169359/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, true, (157193/1000000)⟩, ⟨367, true, (20133/200000)⟩, ⟨149, true, (24453/250000)⟩, ⟨358, true, (48897/500000)⟩, ⟨79, true, (1357/12500)⟩, ⟨78, true, (41277/200000)⟩, ⟨17, true, (121579/1000000)⟩, ⟨26, true, (169359/1000000)⟩, ⟨147, true, (161083/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨36, true, (47131/200000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨259, true, (312249/1000000)⟩, ⟨135, true, (699881/1000000)⟩, ⟨249, true, (86771/125000)⟩, ⟨35, true, (86771/125000)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨479, true, (48263/250000)⟩, ⟨127, true, (1634/15625)⟩, ⟨568, true, (4221/40000)⟩, ⟨136, false, (96763/200000)⟩, ⟨36, false, (62183/125000)⟩, ⟨145, false, (153/500)⟩, ⟨56, true, (286031/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 19, 20, 21, 24, 25, 31, 32, 34, 36, 37, 42, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [15, 37, 44, 6, 24, 43, 22], ⟨157, true, (8239/40000)⟩⟩, ⟨.polynomial 22, [3, 50, 10, 40, 15, 38, 30], ⟨679, true, (94407/1000000)⟩⟩, ⟨.polynomial 23, [49, 39, 44, 3, 15, 41, 28], ⟨567, true, (101549/1000000)⟩⟩, ⟨.polynomial 50, [10, 63, 55], ⟨24, true, (355359/1000000)⟩⟩, ⟨.polynomial 27, [63, 8, 22], ⟨49, true, (98653/250000)⟩⟩, ⟨.polynomial 28, [63, 60, 2], ⟨56, true, (287549/1000000)⟩⟩, ⟨.polynomial 51, [12, 61, 43], ⟨16, true, (307579/1000000)⟩⟩, ⟨.polynomial 52, [36, 59, 7], ⟨126, false, (313151/500000)⟩⟩]
def state10 : List Endpoint := [⟨126, false, (313151/500000)⟩, ⟨16, true, (307579/1000000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨49, true, (98653/250000)⟩, ⟨24, true, (355359/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨679, true, (94407/1000000)⟩, ⟨157, true, (8239/40000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [52, 9, 5], ⟨357, true, (147607/500000)⟩⟩, ⟨.polynomial 31, [52, 10, 46], ⟨136, true, (57333/200000)⟩⟩, ⟨.polynomial 53, [7, 30, 46], ⟨578, true, (150037/500000)⟩⟩, ⟨.polynomial 54, [4, 32], ⟨13, true, (162113/1000000)⟩⟩, ⟨.polynomial 32, [5, 29], ⟨15, true, (32079/200000)⟩⟩, ⟨.polynomial 35, [26], ⟨345, false, (300119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 66, 74, 21, 9, 28], ⟨469, true, (36687/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [49, 59, 9, 25, 49], ⟨36, false, (247973/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, false, (247973/500000)⟩, ⟨469, true, (36687/250000)⟩, ⟨345, false, (300119/1000000)⟩, ⟨15, true, (32079/200000)⟩, ⟨13, true, (162113/1000000)⟩, ⟨578, true, (150037/500000)⟩, ⟨136, true, (57333/200000)⟩, ⟨357, true, (147607/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [50, 60, 10, 26, 4, 41], ⟨136, false, (95749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [51, 61, 11, 27, 4, 30], ⟨156, true, (123313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [52, 62, 12, 28, 75, 21], ⟨568, true, (105719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [50, 8, 24, 77, 53, 22], ⟨357, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 28, 39, 71, 32, 60, 58], ⟨579, true, (133293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [49, 39, 69, 72, 74, 30], ⟨127, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [14, 59, 71, 0, 36, 24, 7], ⟨479, true, (3891/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 23, 13, 39, 85, 19, 84], ⟨26, true, (89403/500000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (89403/500000)⟩, ⟨479, true, (3891/20000)⟩, ⟨127, true, (52381/500000)⟩, ⟨579, true, (133293/1000000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨156, true, (123313/500000)⟩, ⟨136, false, (95749/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [49, 6, 14, 68, 39, 12], ⟨36, true, (122117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [50, 7, 15, 69, 59, 12], ⟨56, false, (479811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [51, 8, 16, 70, 73, 72], ⟨346, true, (11403/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [52, 26, 70, 18, 13, 50], ⟨457, false, (5443/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 25, 29, 72, 73, 69, 39], ⟨468, true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 66, 30, 72, 75, 29], ⟨147, true, (3307/20000)⟩⟩, ⟨.polynomial 36, [85, 31], ⟨35, true, (140103/200000)⟩⟩, ⟨.polynomial 37, [70, 29], ⟨249, true, (694257/1000000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨147, true, (3307/20000)⟩, ⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨36, true, (122117/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨147, true, (3307/20000)⟩, ⟨468, true, (64179/500000)⟩, ⟨457, false, (5443/20000)⟩, ⟨346, true, (11403/100000)⟩, ⟨56, false, (479811/1000000)⟩, ⟨36, true, (122117/500000)⟩, ⟨26, true, (89403/500000)⟩, ⟨479, true, (3891/20000)⟩, ⟨127, true, (52381/500000)⟩, ⟨579, true, (133293/1000000)⟩, ⟨357, false, (566733/1000000)⟩, ⟨568, true, (105719/1000000)⟩, ⟨136, false, (95749/200000)⟩, ⟨36, false, (247973/500000)⟩, ⟨13, true, (162113/1000000)⟩, ⟨136, true, (57333/200000)⟩, ⟨56, true, (287549/1000000)⟩, ⟨567, true, (101549/1000000)⟩, ⟨157, true, (8239/40000)⟩, ⟨149, true, (24453/250000)⟩, ⟨358, true, (48897/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 22, 26, 29, 31, 34, 35, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [19, 36], ⟨135, true, (701399/1000000)⟩⟩, ⟨.polynomial 55, [9, 59, 51], ⟨24, true, (182403/500000)⟩⟩, ⟨.polynomial 39, [9, 60, 7], ⟨34, true, (7051/15625)⟩⟩, ⟨.polynomial 42, [52, 50, 14], ⟨259, true, (319293/1000000)⟩⟩, ⟨.polynomial 56, [14, 52, 40], ⟨126, true, (145381/500000)⟩⟩, ⟨.polynomial 43, [43, 8, 40], ⟨478, true, (157179/500000)⟩⟩, ⟨.polynomial 44, [25, 19, 41], ⟨578, true, (75067/250000)⟩⟩, ⟨.polynomial 6, [67, 29, 8, 59, 36], ⟨38, true, (98597/1000000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (98597/1000000)⟩, ⟨578, true, (75067/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨126, true, (145381/500000)⟩, ⟨259, true, (319293/1000000)⟩, ⟨34, true, (7051/15625)⟩, ⟨24, true, (182403/500000)⟩, ⟨135, true, (701399/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [9, 25, 24, 51, 32], ⟨36, true, (24631/100000)⟩⟩, ⟨.polynomial 11, [68, 30, 63, 60, 41], ⟨129, true, (19559/200000)⟩⟩, ⟨.polynomial 46, [67, 30, 66, 12, 14], ⟨17, true, (12689/100000)⟩⟩, ⟨.polynomial 47, [68, 4, 67, 5, 15], ⟨78, true, (13127/62500)⟩⟩, ⟨.polynomial 48, [69, 23, 68, 21, 16], ⟨79, true, (112031/1000000)⟩⟩, ⟨.polynomial 14, [5, 53, 68, 57, 44], ⟨358, true, (24473/250000)⟩⟩, ⟨.polynomial 15, [14, 51, 4, 53, 40], ⟨149, true, (3057/31250)⟩⟩, ⟨.polynomial 57, [10, 72, 51, 13, 25, 73, 47], ⟨267, true, (46953/500000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨79, true, (112031/1000000)⟩, ⟨78, true, (13127/62500)⟩, ⟨17, true, (12689/100000)⟩, ⟨129, true, (19559/200000)⟩, ⟨36, true, (24631/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [33, 73, 52, 13, 58, 74, 48], ⟨367, true, (51313/500000)⟩⟩, ⟨.polynomial 58, [53, 63, 55, 16, 19, 60, 29], ⟨146, true, (162499/1000000)⟩⟩, ⟨.polynomial 20, [19, 54, 61, 7, 36, 60, 33], ⟨157, true, (52269/250000)⟩⟩, ⟨.polynomial 22, [4, 3, 9, 57, 19, 55, 47], ⟨679, true, (94521/1000000)⟩⟩, ⟨.polynomial 23, [66, 56, 61, 3, 19, 58, 45], ⟨567, true, (101987/1000000)⟩⟩, ⟨.polynomial 27, [78, 8, 30], ⟨49, true, (399581/1000000)⟩⟩, ⟨.polynomial 28, [78, 75, 1], ⟨56, true, (287987/1000000)⟩⟩, ⟨.polynomial 51, [12, 76, 59], ⟨16, true, (31289/100000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (31289/100000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨49, true, (399581/1000000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (94521/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨367, true, (51313/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 52, [52, 74, 6], ⟨126, false, (155249/250000)⟩⟩, ⟨.polynomial 59, [75, 9, 63], ⟨247, true, (139953/500000)⟩⟩, ⟨.polynomial 30, [69, 9, 5], ⟨357, true, (297613/1000000)⟩⟩, ⟨.polynomial 31, [69, 10, 63], ⟨136, true, (144313/500000)⟩⟩, ⟨.polynomial 53, [7, 41, 63], ⟨578, true, (150353/500000)⟩⟩, ⟨.polynomial 54, [5, 43], ⟨13, true, (166463/1000000)⟩⟩, ⟨.polynomial 32, [6, 36], ⟨15, true, (166137/1000000)⟩⟩, ⟨.polynomial 35, [30], ⟨345, false, (298601/1000000)⟩⟩]
def state17 : List Endpoint := [⟨345, false, (298601/1000000)⟩, ⟨15, true, (166137/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨578, true, (150353/500000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨247, true, (139953/500000)⟩, ⟨126, false, (155249/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [66, 82, 90, 40, 10, 32], ⟨469, true, (14743/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [66, 76, 10, 24, 66], ⟨36, false, (123877/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [67, 77, 11, 25, 4, 58], ⟨136, false, (95569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [68, 78, 12, 26, 4, 34], ⟨156, true, (62021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [69, 79, 13, 27, 91, 22], ⟨568, true, (529/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [67, 8, 25, 93, 70, 23], ⟨357, false, (140769/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 40, 48, 12, 34, 77, 75], ⟨579, true, (13569/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [66, 48, 86, 13, 90, 29], ⟨127, true, (104867/1000000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (104867/1000000)⟩, ⟨579, true, (13569/100000)⟩, ⟨357, false, (140769/250000)⟩, ⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨469, true, (14743/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨127, true, (104867/1000000)⟩, ⟨579, true, (13569/100000)⟩, ⟨357, false, (140769/250000)⟩, ⟨568, true, (529/5000)⟩, ⟨156, true, (62021/250000)⟩, ⟨136, false, (95569/200000)⟩, ⟨36, false, (123877/250000)⟩, ⟨469, true, (14743/100000)⟩, ⟨345, false, (298601/1000000)⟩, ⟨15, true, (166137/1000000)⟩, ⟨13, true, (166463/1000000)⟩, ⟨136, true, (144313/500000)⟩, ⟨357, true, (297613/1000000)⟩, ⟨126, false, (155249/250000)⟩, ⟨56, true, (287987/1000000)⟩, ⟨567, true, (101987/1000000)⟩, ⟨679, true, (94521/1000000)⟩, ⟨157, true, (52269/250000)⟩, ⟨146, true, (162499/1000000)⟩, ⟨367, true, (51313/500000)⟩, ⟨267, true, (46953/500000)⟩, ⟨149, true, (3057/31250)⟩, ⟨358, true, (24473/250000)⟩, ⟨478, true, (157179/500000)⟩, ⟨24, true, (182403/500000)⟩, ⟨249, true, (694257/1000000)⟩, ⟨35, true, (140103/200000)⟩, ⟨346, true, (11403/100000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 34, 38, 40, 41, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [13, 41, 20, 0, 25, 21, 7], ⟨479, true, (97761/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [31, 19, 12, 28, 65, 25, 64], ⟨26, true, (22813/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 6, 13, 50, 28, 12], ⟨36, true, (248339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [32, 7, 14, 51, 41, 12], ⟨56, false, (477241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [33, 8, 15, 52, 55, 54], ⟨346, true, (57153/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [34, 22, 52, 17, 13, 33], ⟨457, false, (33971/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 21, 25, 54, 55, 51, 29], ⟨468, true, (3239/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 48, 26, 54, 57, 25], ⟨147, true, (33339/200000)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (33339/200000)⟩, ⟨468, true, (3239/25000)⟩, ⟨457, false, (33971/125000)⟩, ⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨36, true, (248339/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (97761/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [65, 27], ⟨35, true, (175619/250000)⟩⟩, ⟨.polynomial 37, [52, 25], ⟨249, true, (694371/1000000)⟩⟩, ⟨.polynomial 38, [25, 51], ⟨135, true, (701837/1000000)⟩⟩, ⟨.polynomial 55, [9, 73, 65], ⟨24, true, (46063/125000)⟩⟩, ⟨.polynomial 39, [9, 74, 7], ⟨34, true, (91129/200000)⟩⟩, ⟨.polynomial 42, [66, 65, 14], ⟨259, true, (32169/100000)⟩⟩, ⟨.polynomial 56, [14, 34, 55], ⟨126, true, (291773/1000000)⟩⟩, ⟨.polynomial 43, [58, 8, 55], ⟨478, true, (7889/25000)⟩⟩]
def state20 : List Endpoint := [⟨478, true, (7889/25000)⟩, ⟨126, true, (291773/1000000)⟩, ⟨259, true, (32169/100000)⟩, ⟨34, true, (91129/200000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (694371/1000000)⟩, ⟨35, true, (175619/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [31, 19, 56], ⟨578, true, (300787/1000000)⟩⟩, ⟨.polynomial 6, [81, 39, 8, 73, 51], ⟨38, true, (98851/1000000)⟩⟩, ⟨.polynomial 7, [9, 29, 28, 66, 47], ⟨36, true, (49797/200000)⟩⟩, ⟨.polynomial 11, [82, 40, 77, 74, 56], ⟨129, true, (24449/250000)⟩⟩, ⟨.polynomial 46, [81, 37, 80, 12, 14], ⟨17, true, (12859/100000)⟩⟩, ⟨.polynomial 47, [82, 4, 81, 5, 15], ⟨78, true, (52729/250000)⟩⟩, ⟨.polynomial 48, [83, 23, 82, 21, 16], ⟨79, true, (113341/1000000)⟩⟩, ⟨.polynomial 14, [5, 68, 82, 72, 59], ⟨358, true, (97923/1000000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (97923/1000000)⟩, ⟨79, true, (113341/1000000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨129, true, (24449/250000)⟩, ⟨36, true, (49797/200000)⟩, ⟨38, true, (98851/1000000)⟩, ⟨578, true, (300787/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [14, 66, 4, 68, 55], ⟨149, true, (48919/500000)⟩⟩, ⟨.polynomial 57, [10, 86, 66, 13, 25, 87, 62], ⟨267, true, (94501/1000000)⟩⟩, ⟨.polynomial 49, [37, 87, 67, 13, 73, 88, 63], ⟨367, true, (103409/1000000)⟩⟩, ⟨.polynomial 58, [68, 78, 70, 16, 19, 75, 29], ⟨146, true, (163849/1000000)⟩⟩, ⟨.polynomial 20, [19, 69, 76, 7, 42, 75, 34], ⟨157, true, (21003/100000)⟩⟩, ⟨.polynomial 22, [4, 3, 9, 72, 19, 70, 62], ⟨679, true, (94601/1000000)⟩⟩, ⟨.polynomial 23, [81, 71, 76, 3, 19, 73, 60], ⟨567, true, (102143/1000000)⟩⟩, ⟨.polynomial 27, [92, 8, 30], ⟨49, true, (401863/1000000)⟩⟩]
def state22 : List Endpoint := [⟨49, true, (401863/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (94601/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨49, true, (401863/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨679, true, (94601/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨146, true, (163849/1000000)⟩, ⟨367, true, (103409/1000000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨78, true, (52729/250000)⟩, ⟨17, true, (12859/100000)⟩, ⟨129, true, (24449/250000)⟩, ⟨36, true, (49797/200000)⟩, ⟨478, true, (7889/25000)⟩, ⟨259, true, (32169/100000)⟩, ⟨24, true, (46063/125000)⟩, ⟨135, true, (701837/1000000)⟩, ⟨249, true, (694371/1000000)⟩, ⟨35, true, (175619/250000)⟩, ⟨147, true, (33339/200000)⟩, ⟨346, true, (57153/500000)⟩, ⟨56, false, (477241/1000000)⟩, ⟨26, true, (22813/125000)⟩, ⟨479, true, (97761/500000)⟩, ⟨127, true, (104867/1000000)⟩, ⟨568, true, (529/5000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 18, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 35, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [58, 55, 1], ⟨56, true, (288143/1000000)⟩⟩, ⟨.polynomial 51, [11, 56, 40], ⟨16, true, (31459/100000)⟩⟩, ⟨.polynomial 52, [33, 54, 6], ⟨126, false, (309823/500000)⟩⟩, ⟨.polynomial 59, [55, 9, 44], ⟨247, true, (280501/1000000)⟩⟩, ⟨.polynomial 30, [50, 9, 5], ⟨357, true, (37319/125000)⟩⟩, ⟨.polynomial 31, [50, 10, 44], ⟨136, true, (289409/1000000)⟩⟩, ⟨.polynomial 53, [7, 31, 44], ⟨578, true, (300943/1000000)⟩⟩, ⟨.polynomial 32, [5, 28], ⟨15, true, (16783/100000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (16783/100000)⟩, ⟨578, true, (300943/1000000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨357, true, (37319/125000)⟩, ⟨247, true, (280501/1000000)⟩, ⟨126, false, (309823/500000)⟩, ⟨16, true, (31459/100000)⟩, ⟨56, true, (288143/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [0], ⟨13, true, (16783/100000)⟩⟩, ⟨.polynomial 35, [25], ⟨345, false, (298163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [47, 62, 70, 32, 10, 27], ⟨469, true, (147753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [47, 57, 10, 23, 47], ⟨36, false, (61919/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [48, 58, 11, 24, 3, 39], ⟨136, false, (59693/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [49, 59, 12, 25, 5, 29], ⟨156, true, (62133/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [50, 60, 13, 26, 71, 22], ⟨568, true, (26457/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [48, 8, 24, 73, 51, 23], ⟨357, false, (140547/250000)⟩⟩]
def state24 : List Endpoint := [⟨357, false, (140547/250000)⟩, ⟨568, true, (26457/250000)⟩, ⟨156, true, (62133/250000)⟩, ⟨136, false, (59693/125000)⟩, ⟨36, false, (61919/125000)⟩, ⟨469, true, (147753/1000000)⟩, ⟨345, false, (298163/1000000)⟩, ⟨13, true, (16783/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 35, 40, 12, 30, 58, 56], ⟨579, true, (136493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [47, 40, 67, 13, 70, 28], ⟨127, true, (104933/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 57, 24, 0, 35, 25, 7], ⟨479, true, (195821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 23, 13, 39, 81, 34, 80], ⟨26, true, (5749/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [47, 6, 14, 66, 38, 11], ⟨36, true, (249757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [48, 7, 15, 67, 57, 13], ⟨56, false, (238139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [49, 8, 16, 68, 71, 70], ⟨346, true, (7151/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [50, 26, 68, 18, 13, 49], ⟨457, false, (54331/200000)⟩⟩]
def state25 : List Endpoint := [⟨457, false, (54331/200000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨36, true, (249757/1000000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (195821/1000000)⟩, ⟨127, true, (104933/1000000)⟩, ⟨579, true, (136493/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 25, 29, 70, 71, 67, 37], ⟨468, true, (129817/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 64, 30, 70, 73, 29], ⟨147, true, (167063/1000000)⟩⟩, ⟨.polynomial 36, [81, 31], ⟨35, true, (703259/1000000)⟩⟩, ⟨.polynomial 37, [68, 29], ⟨249, true, (694451/1000000)⟩⟩, ⟨.polynomial 38, [29, 67], ⟨135, true, (701993/1000000)⟩⟩, ⟨.polynomial 55, [9, 89, 81], ⟨24, true, (23123/62500)⟩⟩, ⟨.polynomial 39, [9, 90, 7], ⟨34, true, (457173/1000000)⟩⟩, ⟨.polynomial 42, [82, 81, 14], ⟨259, true, (322493/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (322493/1000000)⟩, ⟨34, true, (457173/1000000)⟩, ⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (694451/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨259, true, (322493/1000000)⟩, ⟨34, true, (457173/1000000)⟩, ⟨24, true, (23123/62500)⟩, ⟨135, true, (701993/1000000)⟩, ⟨249, true, (694451/1000000)⟩, ⟨35, true, (703259/1000000)⟩, ⟨147, true, (167063/1000000)⟩, ⟨468, true, (129817/1000000)⟩, ⟨457, false, (54331/200000)⟩, ⟨346, true, (7151/62500)⟩, ⟨56, false, (238139/500000)⟩, ⟨26, true, (5749/31250)⟩, ⟨479, true, (195821/1000000)⟩, ⟨127, true, (104933/1000000)⟩, ⟨579, true, (136493/1000000)⟩, ⟨357, false, (140547/250000)⟩, ⟨568, true, (26457/250000)⟩, ⟨36, false, (61919/125000)⟩, ⟨13, true, (16783/100000)⟩, ⟨136, true, (289409/1000000)⟩, ⟨56, true, (288143/1000000)⟩, ⟨567, true, (102143/1000000)⟩, ⟨157, true, (21003/100000)⟩, ⟨267, true, (94501/1000000)⟩, ⟨149, true, (48919/500000)⟩, ⟨358, true, (97923/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 23, 26, 31, 33, 35, 38, 39, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [13, 23, 39], ⟨126, true, (146217/500000)⟩⟩, ⟨.polynomial 43, [42, 8, 39], ⟨478, true, (315817/1000000)⟩⟩, ⟨.polynomial 44, [23, 18, 40], ⟨578, true, (300971/1000000)⟩⟩, ⟨.polynomial 6, [65, 28, 8, 57, 35], ⟨38, true, (12369/125000)⟩⟩, ⟨.polynomial 7, [9, 23, 22, 50, 31], ⟨36, true, (7813/31250)⟩⟩, ⟨.polynomial 11, [66, 29, 61, 58, 40], ⟨129, true, (48899/500000)⟩⟩, ⟨.polynomial 46, [65, 28, 64, 12, 14], ⟨17, true, (16137/125000)⟩⟩, ⟨.polynomial 47, [66, 4, 65, 5, 15], ⟨78, true, (105577/500000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (105577/500000)⟩, ⟨17, true, (16137/125000)⟩, ⟨129, true, (48899/500000)⟩, ⟨36, true, (7813/31250)⟩, ⟨38, true, (12369/125000)⟩, ⟨578, true, (300971/1000000)⟩, ⟨478, true, (315817/1000000)⟩, ⟨126, true, (146217/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 48, [67, 22, 66, 20, 16], ⟨79, true, (56883/500000)⟩⟩, ⟨.polynomial 14, [5, 52, 66, 56, 43], ⟨358, true, (19587/200000)⟩⟩, ⟨.polynomial 15, [14, 50, 4, 52, 39], ⟨149, true, (97849/1000000)⟩⟩, ⟨.polynomial 57, [10, 70, 50, 13, 24, 71, 46], ⟨267, true, (94771/1000000)⟩⟩, ⟨.polynomial 49, [31, 71, 51, 13, 57, 72, 47], ⟨367, true, (20739/200000)⟩⟩, ⟨.polynomial 58, [52, 62, 54, 16, 19, 59, 28], ⟨146, true, (82097/500000)⟩⟩, ⟨.polynomial 20, [19, 53, 60, 7, 34, 59, 31], ⟨157, true, (3287/15625)⟩⟩, ⟨.polynomial 22, [4, 3, 9, 56, 19, 54, 46], ⟨679, true, (94641/1000000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (94641/1000000)⟩, ⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨79, true, (56883/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [65, 55, 60, 3, 19, 57, 44], ⟨567, true, (511/5000)⟩⟩, ⟨.polynomial 27, [76, 8, 29], ⟨49, true, (402587/1000000)⟩⟩, ⟨.polynomial 28, [76, 73, 1], ⟨56, true, (1441/5000)⟩⟩, ⟨.polynomial 51, [12, 74, 58], ⟨16, true, (39387/125000)⟩⟩, ⟨.polynomial 52, [51, 72, 6], ⟨126, false, (619301/1000000)⟩⟩, ⟨.polynomial 59, [73, 9, 62], ⟨247, true, (280771/1000000)⟩⟩, ⟨.polynomial 30, [68, 9, 5], ⟨357, true, (59779/200000)⟩⟩, ⟨.polynomial 31, [68, 10, 62], ⟨136, true, (57939/200000)⟩⟩]
def state29 : List Endpoint := [⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨247, true, (280771/1000000)⟩, ⟨126, false, (619301/1000000)⟩, ⟨16, true, (39387/125000)⟩, ⟨56, true, (1441/5000)⟩, ⟨49, true, (402587/1000000)⟩, ⟨567, true, (511/5000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [7, 40, 62], ⟨578, true, (75257/250000)⟩⟩, ⟨.polynomial 32, [5, 35], ⟨15, true, (42099/250000)⟩⟩, ⟨.polynomial 33, [0], ⟨13, true, (42099/250000)⟩⟩, ⟨.polynomial 35, [30], ⟨345, false, (298007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 80, 88, 39, 10, 32], ⟨469, true, (147861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [65, 75, 10, 24, 65], ⟨36, false, (99059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 76, 11, 25, 3, 57], ⟨136, false, (477427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [67, 77, 12, 26, 5, 34], ⟨156, true, (248689/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (248689/1000000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩, ⟨469, true, (147861/1000000)⟩, ⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨15, true, (42099/250000)⟩, ⟨578, true, (75257/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [68, 78, 13, 27, 89, 22], ⟨568, true, (52919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 8, 25, 91, 69, 23], ⟨357, false, (561949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 40, 47, 12, 34, 76, 74], ⟨579, true, (68371/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [65, 47, 85, 13, 88, 29], ⟨127, true, (26241/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 75, 24, 0, 40, 25, 7], ⟨479, true, (48979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [65, 23, 13, 46, 99, 39, 98], ⟨26, true, (92271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [65, 6, 14, 84, 43, 11], ⟨36, true, (50061/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [66, 7, 15, 85, 75, 13], ⟨56, false, (118983/250000)⟩⟩]
def state31 : List Endpoint := [⟨56, false, (118983/250000)⟩, ⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (48979/250000)⟩, ⟨127, true, (26241/250000)⟩, ⟨579, true, (68371/500000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨568, true, (52919/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨56, false, (118983/250000)⟩, ⟨36, true, (50061/200000)⟩, ⟨26, true, (92271/500000)⟩, ⟨479, true, (48979/250000)⟩, ⟨127, true, (26241/250000)⟩, ⟨579, true, (68371/500000)⟩, ⟨357, false, (561949/1000000)⟩, ⟨568, true, (52919/500000)⟩, ⟨156, true, (248689/1000000)⟩, ⟨136, false, (477427/1000000)⟩, ⟨36, false, (99059/200000)⟩, ⟨345, false, (298007/1000000)⟩, ⟨13, true, (42099/250000)⟩, ⟨136, true, (57939/200000)⟩, ⟨357, true, (59779/200000)⟩, ⟨56, true, (1441/5000)⟩, ⟨567, true, (511/5000)⟩, ⟨679, true, (94641/1000000)⟩, ⟨157, true, (3287/15625)⟩, ⟨146, true, (82097/500000)⟩, ⟨367, true, (20739/200000)⟩, ⟨267, true, (94771/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (19587/200000)⟩, ⟨478, true, (315817/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 30, 38, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [26, 8, 13, 45, 48, 47], ⟨346, true, (114457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [27, 19, 45, 15, 12, 26], ⟨457, false, (135807/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 18, 22, 47, 48, 44, 26], ⟨468, true, (1039/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 41, 23, 47, 50, 22], ⟨147, true, (167171/1000000)⟩⟩, ⟨.polynomial 36, [58, 24], ⟨35, true, (140709/200000)⟩⟩, ⟨.polynomial 37, [45, 22], ⟨249, true, (694491/1000000)⟩⟩, ⟨.polynomial 38, [22, 44], ⟨135, true, (14041/20000)⟩⟩, ⟨.polynomial 55, [9, 66, 58], ⟨24, true, (185271/500000)⟩⟩]
def state32 : List Endpoint := [⟨24, true, (185271/500000)⟩, ⟨135, true, (14041/20000)⟩, ⟨249, true, (694491/1000000)⟩, ⟨35, true, (140709/200000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨468, true, (1039/8000)⟩, ⟨457, false, (135807/500000)⟩, ⟨346, true, (114457/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 39, [9, 67, 7], ⟨34, true, (228881/500000)⟩⟩, ⟨.polynomial 42, [59, 58, 14], ⟨259, true, (161371/500000)⟩⟩, ⟨.polynomial 56, [14, 31, 48], ⟨126, true, (58547/200000)⟩⟩, ⟨.polynomial 43, [51, 8, 48], ⟨478, true, (2527/8000)⟩⟩, ⟨.polynomial 44, [28, 19, 49], ⟨578, true, (150519/500000)⟩⟩, ⟨.polynomial 6, [74, 36, 8, 66, 44], ⟨38, true, (98989/1000000)⟩⟩, ⟨.polynomial 7, [9, 27, 26, 59, 40], ⟨36, true, (313/1250)⟩⟩, ⟨.polynomial 11, [75, 37, 70, 67, 49], ⟨129, true, (97799/1000000)⟩⟩]
def state33 : List Endpoint := [⟨129, true, (97799/1000000)⟩, ⟨36, true, (313/1250)⟩, ⟨38, true, (98989/1000000)⟩, ⟨578, true, (150519/500000)⟩, ⟨478, true, (2527/8000)⟩, ⟨126, true, (58547/200000)⟩, ⟨259, true, (161371/500000)⟩, ⟨34, true, (228881/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [74, 34, 73, 12, 14], ⟨17, true, (32317/250000)⟩⟩, ⟨.polynomial 47, [75, 4, 74, 5, 15], ⟨78, true, (211229/1000000)⟩⟩, ⟨.polynomial 48, [76, 23, 75, 21, 16], ⟨79, true, (113901/1000000)⟩⟩, ⟨.polynomial 14, [5, 61, 75, 65, 52], ⟨358, true, (4897/50000)⟩⟩, ⟨.polynomial 15, [14, 59, 4, 61, 48], ⟨149, true, (48927/500000)⟩⟩, ⟨.polynomial 57, [10, 79, 59, 13, 25, 80, 55], ⟨267, true, (94883/1000000)⟩⟩, ⟨.polynomial 49, [35, 80, 60, 13, 66, 81, 56], ⟨367, true, (103803/1000000)⟩⟩, ⟨.polynomial 58, [61, 71, 63, 16, 19, 68, 29], ⟨146, true, (164291/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨79, true, (113901/1000000)⟩, ⟨78, true, (211229/1000000)⟩, ⟨17, true, (32317/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 20, [19, 62, 69, 7, 39, 68, 34], ⟨157, true, (210489/1000000)⟩⟩, ⟨.polynomial 22, [4, 3, 9, 65, 19, 63, 55], ⟨679, true, (47329/500000)⟩⟩, ⟨.polynomial 23, [74, 64, 69, 3, 19, 66, 53], ⟨567, true, (51111/500000)⟩⟩, ⟨.polynomial 27, [85, 8, 30], ⟨49, true, (402817/1000000)⟩⟩, ⟨.polynomial 28, [85, 82, 1], ⟨56, true, (144111/500000)⟩⟩, ⟨.polynomial 51, [12, 83, 67], ⟨16, true, (78817/250000)⟩⟩, ⟨.polynomial 52, [60, 81, 6], ⟨126, false, (154801/250000)⟩⟩, ⟨.polynomial 59, [82, 9, 71], ⟨247, true, (280883/1000000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (280883/1000000)⟩, ⟨126, false, (154801/250000)⟩, ⟨16, true, (78817/250000)⟩, ⟨56, true, (144111/500000)⟩, ⟨49, true, (402817/1000000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (47329/500000)⟩, ⟨157, true, (210489/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [77, 9, 5], ⟨357, true, (11961/40000)⟩⟩, ⟨.polynomial 31, [77, 10, 71], ⟨136, true, (289803/1000000)⟩⟩, ⟨.polynomial 53, [7, 41, 71], ⟨578, true, (15053/50000)⟩⟩, ⟨.polynomial 32, [5, 35], ⟨15, true, (33719/200000)⟩⟩, ⟨.polynomial 33, [0], ⟨13, true, (33719/200000)⟩⟩, ⟨.polynomial 35, [30], ⟨345, false, (5959/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [74, 89, 97, 40, 10, 32], ⟨469, true, (73949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [74, 84, 10, 24, 74], ⟨36, false, (495273/1000000)⟩⟩]
def state36 : List Endpoint := [⟨36, false, (495273/1000000)⟩, ⟨469, true, (73949/500000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨15, true, (33719/200000)⟩, ⟨578, true, (15053/50000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨357, true, (11961/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨36, false, (495273/1000000)⟩, ⟨469, true, (73949/500000)⟩, ⟨345, false, (5959/20000)⟩, ⟨13, true, (33719/200000)⟩, ⟨15, true, (33719/200000)⟩, ⟨578, true, (15053/50000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨357, true, (11961/40000)⟩, ⟨247, true, (280883/1000000)⟩, ⟨126, false, (154801/250000)⟩, ⟨56, true, (144111/500000)⟩, ⟨567, true, (51111/500000)⟩, ⟨679, true, (47329/500000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨146, true, (164291/1000000)⟩, ⟨367, true, (103803/1000000)⟩, ⟨267, true, (94883/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨358, true, (4897/50000)⟩, ⟨78, true, (211229/1000000)⟩, ⟨129, true, (97799/1000000)⟩, ⟨36, true, (313/1250)⟩, ⟨478, true, (2527/8000)⟩, ⟨259, true, (161371/500000)⟩, ⟨24, true, (185271/500000)⟩, ⟨135, true, (14041/20000)⟩, ⟨249, true, (694491/1000000)⟩, ⟨35, true, (140709/200000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨346, true, (114457/1000000)⟩, ⟨479, true, (48979/250000)⟩, ⟨127, true, (26241/250000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 28, 30, 32, 33, 34, 35, 36, 39, 43, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [42, 52, 10, 21, 3, 33], ⟨136, false, (59673/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [43, 53, 11, 22, 5, 26], ⟨156, true, (248747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [44, 54, 12, 23, 64, 20], ⟨568, true, (52921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [42, 8, 22, 66, 45, 21], ⟨357, false, (280937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 32, 35, 12, 27, 52, 50], ⟨579, true, (136817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [41, 35, 61, 13, 63, 25], ⟨127, true, (104977/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 51, 22, 0, 32, 23, 7], ⟨479, true, (48987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [41, 21, 13, 36, 74, 31, 73], ⟨26, true, (92383/500000)⟩⟩]
def state37 : List Endpoint := [⟨26, true, (92383/500000)⟩, ⟨479, true, (48987/250000)⟩, ⟨127, true, (104977/1000000)⟩, ⟨579, true, (136817/1000000)⟩, ⟨357, false, (280937/500000)⟩, ⟨568, true, (52921/500000)⟩, ⟨156, true, (248747/1000000)⟩, ⟨136, false, (59673/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [41, 6, 14, 60, 35, 11], ⟨36, true, (62627/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [42, 7, 15, 61, 51, 13], ⟨56, false, (475803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [43, 8, 16, 62, 65, 64], ⟨346, true, (14309/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [44, 24, 62, 18, 13, 43], ⟨457, false, (271599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [8, 23, 27, 64, 65, 61, 34], ⟨468, true, (129889/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 58, 28, 64, 67, 27], ⟨147, true, (33441/200000)⟩⟩, ⟨.polynomial 36, [74, 29], ⟨35, true, (703653/1000000)⟩⟩, ⟨.polynomial 37, [62, 27], ⟨249, true, (173627/250000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨147, true, (33441/200000)⟩, ⟨468, true, (129889/1000000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨36, true, (62627/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [27, 61], ⟨135, true, (87759/125000)⟩⟩, ⟨.polynomial 55, [9, 82, 74], ⟨24, true, (185383/500000)⟩⟩, ⟨.polynomial 39, [9, 83, 7], ⟨34, true, (22899/50000)⟩⟩, ⟨.polynomial 56, [13, 35, 64], ⟨126, true, (14643/50000)⟩⟩, ⟨.polynomial 43, [67, 7, 64], ⟨478, true, (315889/1000000)⟩⟩, ⟨.polynomial 44, [32, 18, 65], ⟨578, true, (37633/125000)⟩⟩, ⟨.polynomial 6, [89, 40, 7, 81, 60], ⟨38, true, (99003/1000000)⟩⟩, ⟨.polynomial 7, [8, 29, 26, 75, 56], ⟨36, true, (250543/1000000)⟩⟩]
def state39 : List Endpoint := [⟨36, true, (250543/1000000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨578, true, (37633/125000)⟩, ⟨478, true, (315889/1000000)⟩, ⟨126, true, (14643/50000)⟩, ⟨34, true, (22899/50000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨36, true, (250543/1000000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨578, true, (37633/125000)⟩, ⟨478, true, (315889/1000000)⟩, ⟨126, true, (14643/50000)⟩, ⟨34, true, (22899/50000)⟩, ⟨24, true, (185383/500000)⟩, ⟨135, true, (87759/125000)⟩, ⟨249, true, (173627/250000)⟩, ⟨35, true, (703653/1000000)⟩, ⟨147, true, (33441/200000)⟩, ⟨457, false, (271599/1000000)⟩, ⟨346, true, (14309/125000)⟩, ⟨56, false, (475803/1000000)⟩, ⟨26, true, (92383/500000)⟩, ⟨479, true, (48987/250000)⟩, ⟨127, true, (104977/1000000)⟩, ⟨579, true, (136817/1000000)⟩, ⟨357, false, (280937/500000)⟩, ⟨568, true, (52921/500000)⟩, ⟨36, false, (495273/1000000)⟩, ⟨136, true, (289803/1000000)⟩, ⟨56, true, (144111/500000)⟩, ⟨157, true, (210489/1000000)⟩, ⟨149, true, (48927/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 30, 34, 37, 41, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 11, [57, 24, 52, 50, 33], ⟨129, true, (489/5000)⟩⟩, ⟨.polynomial 46, [56, 24, 55, 11, 12], ⟨17, true, (8083/62500)⟩⟩, ⟨.polynomial 47, [57, 4, 56, 5, 13], ⟨78, true, (105627/500000)⟩⟩, ⟨.polynomial 48, [58, 20, 57, 18, 14], ⟨79, true, (14243/125000)⟩⟩, ⟨.polynomial 14, [5, 45, 57, 49, 36], ⟨358, true, (48971/500000)⟩⟩, ⟨.polynomial 15, [13, 43, 4, 45, 33], ⟨149, true, (1529/15625)⟩⟩, ⟨.polynomial 57, [10, 61, 43, 12, 22, 62, 39], ⟨267, true, (5933/62500)⟩⟩, ⟨.polynomial 49, [28, 62, 44, 12, 50, 63, 40], ⟨367, true, (103843/1000000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (103843/1000000)⟩, ⟨267, true, (5933/62500)⟩, ⟨149, true, (1529/15625)⟩, ⟨358, true, (48971/500000)⟩, ⟨79, true, (14243/125000)⟩, ⟨78, true, (105627/500000)⟩, ⟨17, true, (8083/62500)⟩, ⟨129, true, (489/5000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [45, 55, 47, 15, 18, 52, 26], ⟨146, true, (82161/500000)⟩⟩, ⟨.polynomial 20, [18, 46, 53, 7, 31, 52, 29], ⟨157, true, (105267/500000)⟩⟩, ⟨.polynomial 22, [4, 3, 9, 49, 18, 47, 40], ⟨679, true, (18933/200000)⟩⟩, ⟨.polynomial 23, [58, 48, 53, 3, 18, 50, 38], ⟨567, true, (102229/1000000)⟩⟩, ⟨.polynomial 27, [67, 8, 27], ⟨49, true, (100723/250000)⟩⟩, ⟨.polynomial 28, [67, 64, 1], ⟨56, true, (288229/1000000)⟩⟩, ⟨.polynomial 51, [12, 65, 51], ⟨16, true, (4927/15625)⟩⟩, ⟨.polynomial 52, [45, 64, 6], ⟨126, false, (619173/1000000)⟩⟩]
def state41 : List Endpoint := [⟨126, false, (619173/1000000)⟩, ⟨16, true, (4927/15625)⟩, ⟨56, true, (288229/1000000)⟩, ⟨49, true, (100723/250000)⟩, ⟨567, true, (102229/1000000)⟩, ⟨679, true, (18933/200000)⟩, ⟨157, true, (105267/500000)⟩, ⟨146, true, (82161/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 59, [65, 9, 55], ⟨247, true, (8779/31250)⟩⟩, ⟨.polynomial 30, [61, 9, 5], ⟨357, true, (4673/15625)⟩⟩, ⟨.polynomial 31, [61, 10, 55], ⟨136, true, (289843/1000000)⟩⟩, ⟨.polynomial 53, [7, 38, 55], ⟨578, true, (301071/1000000)⟩⟩, ⟨.polynomial 32, [5, 33], ⟨15, true, (168667/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨13, true, (168667/1000000)⟩⟩, ⟨.polynomial 35, [29], ⟨345, false, (37241/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 72, 79, 37, 10, 31], ⟨469, true, (14791/100000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (14791/100000)⟩, ⟨345, false, (37241/125000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨15, true, (168667/1000000)⟩, ⟨578, true, (301071/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨357, true, (4673/15625)⟩, ⟨247, true, (8779/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [58, 68, 10, 24, 2, 50], ⟨136, false, (477369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [59, 69, 11, 25, 4, 32], ⟨156, true, (248767/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [57, 6, 23, 80, 60, 21], ⟨357, false, (70231/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [56, 42, 75, 10, 77, 26], ⟨127, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [12, 65, 21, 0, 36, 22, 4], ⟨479, true, (4899/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [56, 20, 10, 41, 87, 35, 86], ⟨26, true, (46213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [56, 4, 11, 74, 39, 8], ⟨36, true, (250583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [57, 5, 12, 75, 65, 10], ⟨56, false, (95151/200000)⟩⟩]
def state43 : List Endpoint := [⟨56, false, (95151/200000)⟩, ⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩, ⟨479, true, (4899/25000)⟩, ⟨127, true, (52491/500000)⟩, ⟨357, false, (70231/125000)⟩, ⟨156, true, (248767/1000000)⟩, ⟨136, false, (477369/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨56, false, (95151/200000)⟩, ⟨36, true, (250583/1000000)⟩, ⟨26, true, (46213/250000)⟩, ⟨479, true, (4899/25000)⟩, ⟨127, true, (52491/500000)⟩, ⟨357, false, (70231/125000)⟩, ⟨156, true, (248767/1000000)⟩, ⟨136, false, (477369/1000000)⟩, ⟨345, false, (37241/125000)⟩, ⟨13, true, (168667/1000000)⟩, ⟨136, true, (289843/1000000)⟩, ⟨357, true, (4673/15625)⟩, ⟨567, true, (102229/1000000)⟩, ⟨679, true, (18933/200000)⟩, ⟨157, true, (105267/500000)⟩, ⟨146, true, (82161/500000)⟩, ⟨367, true, (103843/1000000)⟩, ⟨267, true, (5933/62500)⟩, ⟨129, true, (489/5000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 20, 21, 22, 23, 24, 25, 31, 57, 58, 59, 60, 61, 62, 65, 66, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [20, 6, 10, 33, 35, 34], ⟨346, true, (57239/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [21, 15, 33, 12, 9, 20], ⟨457, false, (135797/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 29, 18, 34, 36, 17], ⟨147, true, (10451/62500)⟩⟩, ⟨.polynomial 36, [42, 19], ⟨35, true, (703693/1000000)⟩⟩, ⟨.polynomial 37, [33, 17], ⟨249, true, (138903/200000)⟩⟩, ⟨.polynomial 38, [17, 32], ⟨135, true, (702079/1000000)⟩⟩, ⟨.polynomial 55, [8, 49, 43], ⟨24, true, (92713/250000)⟩⟩, ⟨.polynomial 39, [8, 50, 6], ⟨34, true, (458061/1000000)⟩⟩]
def state44 : List Endpoint := [⟨34, true, (458061/1000000)⟩, ⟨24, true, (92713/250000)⟩, ⟨135, true, (702079/1000000)⟩, ⟨249, true, (138903/200000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨147, true, (10451/62500)⟩, ⟨457, false, (135797/500000)⟩, ⟨346, true, (57239/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [12, 25, 35], ⟨126, true, (29291/100000)⟩⟩, ⟨.polynomial 7, [5, 19, 18, 42, 29], ⟨36, true, (62649/250000)⟩⟩, ⟨.polynomial 46, [52, 24, 51, 7, 8], ⟨17, true, (2587/20000)⟩⟩, ⟨.polynomial 15, [6, 39, 29, 41, 33], ⟨149, true, (97857/1000000)⟩⟩, ⟨.polynomial 57, [3, 54, 39, 5, 16, 55, 37], ⟨267, true, (18989/200000)⟩⟩, ⟨.polynomial 49, [23, 55, 40, 5, 45, 56, 38], ⟨367, true, (51929/500000)⟩⟩, ⟨.polynomial 58, [41, 49, 43, 8, 11, 47, 19], ⟨146, true, (164333/1000000)⟩⟩, ⟨.polynomial 22, [3, 2, 33, 44, 10, 42, 39], ⟨679, true, (23667/250000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (23667/250000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨367, true, (51929/500000)⟩, ⟨267, true, (18989/200000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨17, true, (2587/20000)⟩, ⟨36, true, (62649/250000)⟩, ⟨126, true, (29291/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 23, [51, 43, 47, 2, 10, 45, 37], ⟨567, true, (12779/125000)⟩⟩, ⟨.polynomial 28, [58, 56, 0], ⟨56, true, (36029/125000)⟩⟩, ⟨.polynomial 51, [7, 57, 45], ⟨16, true, (6307/20000)⟩⟩, ⟨.polynomial 59, [56, 6, 48], ⟨247, true, (56189/200000)⟩⟩, ⟨.polynomial 31, [52, 6, 47], ⟨136, true, (144929/500000)⟩⟩, ⟨.polynomial 32, [2, 21], ⟨15, true, (168693/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨13, true, (168693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [49, 56, 5, 13, 1, 17], ⟨156, true, (9951/40000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (9951/40000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨15, true, (168693/1000000)⟩, ⟨136, true, (144929/500000)⟩, ⟨247, true, (56189/200000)⟩, ⟨16, true, (6307/20000)⟩, ⟨56, true, (36029/125000)⟩, ⟨567, true, (12779/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨156, true, (9951/40000)⟩, ⟨13, true, (168693/1000000)⟩, ⟨136, true, (144929/500000)⟩, ⟨247, true, (56189/200000)⟩, ⟨567, true, (12779/125000)⟩, ⟨679, true, (23667/250000)⟩, ⟨146, true, (164333/1000000)⟩, ⟨267, true, (18989/200000)⟩, ⟨149, true, (97857/1000000)⟩, ⟨24, true, (92713/250000)⟩, ⟨35, true, (703693/1000000)⟩, ⟨346, true, (57239/500000)⟩, ⟨479, true, (4899/25000)⟩, ⟨129, true, (489/5000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 7, 8, 9, 11, 12, 17, 20, 23, 27, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [17, 12, 28, 3, 30, 13], ⟨127, true, (13123/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 7, 3, 12, 36, 10, 35], ⟨26, true, (92443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [17, 2, 4, 27, 12, 3], ⟨36, true, (250611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [18, 3, 5, 28, 30, 29], ⟨346, true, (1431/12500)⟩⟩, ⟨.polynomial 37, [26, 9], ⟨249, true, (347259/500000)⟩⟩, ⟨.polynomial 38, [9, 25], ⟨135, true, (351041/500000)⟩⟩, ⟨.polynomial 55, [4, 39, 35], ⟨24, true, (185443/500000)⟩⟩, ⟨.polynomial 39, [4, 40, 3], ⟨34, true, (458091/1000000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (458091/1000000)⟩, ⟨24, true, (185443/500000)⟩, ⟨135, true, (351041/500000)⟩, ⟨249, true, (347259/500000)⟩, ⟨346, true, (1431/12500)⟩, ⟨36, true, (250611/1000000)⟩, ⟨26, true, (92443/500000)⟩, ⟨127, true, (13123/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [7, 15, 28], ⟨126, true, (292929/1000000)⟩⟩, ⟨.polynomial 57, [0, 41, 29, 2, 8, 42, 28], ⟨267, true, (11869/125000)⟩⟩, ⟨.polynomial 49, [12, 42, 30, 2, 34, 43, 29], ⟨367, true, (103863/1000000)⟩⟩, ⟨.polynomial 22, [19, 1, 24, 33, 6, 31, 29], ⟨679, true, (94669/1000000)⟩⟩, ⟨.polynomial 23, [39, 32, 35, 1, 6, 34, 28], ⟨567, true, (102233/1000000)⟩⟩, ⟨.polynomial 37, [35, 1], ⟨249, true, (694519/1000000)⟩⟩, ⟨.polynomial 38, [1, 34], ⟨135, true, (702083/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨345, false, (297917/1000000)⟩⟩]
def state48 : List Endpoint := [⟨345, false, (297917/1000000)⟩, ⟨135, true, (702083/1000000)⟩, ⟨249, true, (694519/1000000)⟩, ⟨567, true, (102233/1000000)⟩, ⟨679, true, (94669/1000000)⟩, ⟨367, true, (103863/1000000)⟩, ⟨267, true, (11869/125000)⟩, ⟨126, true, (292929/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-694519/1000000),[])]
def factor2 : Polynomial := [((-702083/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (694519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((694519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (297917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((297917/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((111907/200000),(220/251)), ((550341/1000000),(220/251)), ((111907/200000),(220/251)), ((550341/1000000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((91919/125000),1), ((31/251),(56217/125000)), ((31/251),(454211/1000000)), ((35987/50000),1)]

def box0 : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((559017/1000000),(220/251)), ((275019/500000),(220/251)), ((559017/1000000),(220/251)), ((275019/500000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((91919/125000),1), ((31/251),(224981/500000)), ((31/251),(14211/31250)), ((89871/125000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(225317/500000)⟩, ⟨1,12,false,(14211/31250)⟩, ⟨2,4,true,(559017/1000000)⟩, ⟨3,3,true,(275019/500000)⟩, ⟨4,13,true,(89871/125000)⟩, ⟨5,5,true,(275019/500000)⟩, ⟨6,2,true,(559017/1000000)⟩, ⟨0,11,false,(224981/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(473989/1000000)), ((31/251),(545971/1000000)), ((139851/250000),(220/251)), ((68783/125000),(220/251)), ((139851/250000),(220/251)), ((68783/125000),(220/251)), ((115879/250000),(156699/200000)), ((313639/1000000),(13927/20000)), ((43301/200000),(134121/250000)), ((83693/250000),(44251/62500)), ((91919/125000),1), ((31/251),(56217/125000)), ((31/251),(454211/1000000)), ((359773/500000),1)]
def cutGroup1 : List Cut := [⟨1,12,false,(454347/1000000)⟩, ⟨2,4,true,(139851/250000)⟩, ⟨3,3,true,(68783/125000)⟩, ⟨4,13,true,(359773/500000)⟩, ⟨5,5,true,(68783/125000)⟩, ⟨6,2,true,(139851/250000)⟩, ⟨0,11,false,(56217/125000)⟩, ⟨1,12,false,(454211/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨2,4,true,(111907/200000)⟩, ⟨3,3,true,(550341/1000000)⟩, ⟨4,13,true,(35987/50000)⟩, ⟨5,5,true,(550341/1000000)⟩, ⟨6,2,true,(111907/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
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
  exact coordinate_bounds p hbox hs hstate48


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpp
