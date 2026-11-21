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

/-! The scalar contradiction of the RE/HA route Rmmmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmmp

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (6,9,4) false, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb9 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb1
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht1 (by rfl)
  let tb17 := (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (51770779331/156875000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (3262110413/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((3262110413/3937562500))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cap_seed hs (0,2,3) true (105496209/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((105496209/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (51770779331/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-51770779331/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (-1,[(0,6,7)]), (-1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (-1,[137, 467]), (1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(-1,[135, 67]), (1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(-1,[46, 359]), (1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(1,[146, 357]), (-1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(1,[235, 145]), (-1,[245, 135]), (1,[125, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (1,[35, 269]), (-1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (4,5,9,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(1,[13]), (-1,[17]), (-1,[37]), (1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [[(1,[357, 469]), (-1,[579, 346]), (-1,[379, 456]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (-1,[256, 467]), (1,[267, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (3,6,9,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(-1,[235]), (-1,[257]), (1,[237]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(1,[345, 17]), (1,[145, 37]), (-1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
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
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.2
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,6,9,7,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 63], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [3, 27], ⟨567, false, (55329/200000)⟩⟩, ⟨.polynomial 2, [24, 75, 57], ⟨26, false, (63/125)⟩⟩, ⟨.polynomial 3, [21, 72, 45], ⟨36, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [6, 46, 43], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [84, 75, 83, 81, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [85, 49, 0, 66, 24], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 7, [86, 48, 83, 65, 17], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨36, false, (100899/200000)⟩, ⟨26, false, (63/125)⟩, ⟨567, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 47, 2, 50, 10], ⟨36, true, (58041/250000)⟩⟩, ⟨.polynomial 9, [2, 53, 67, 55, 10], ⟨234, true, (54007/500000)⟩⟩, ⟨.polynomial 10, [57, 49, 56, 52, 12], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [87, 40, 81, 51, 13], ⟨59, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [81, 53, 79, 54, 30], ⟨568, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [73, 42, 66, 53, 15], ⟨259, true, (2693/20000)⟩⟩, ⟨.polynomial 14, [70, 43, 63, 49, 20], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 15, [84, 51, 77, 57, 11], ⟨569, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (102863/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨259, true, (2693/20000)⟩, ⟨568, true, (103239/1000000)⟩, ⟨59, true, (103239/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨234, true, (54007/500000)⟩, ⟨36, true, (58041/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 40, 79, 3, 14], ⟨68, true, (128497/1000000)⟩⟩, ⟨.polynomial 17, [69, 56, 68, 59, 12], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [63, 44, 56, 49, 17], ⟨147, true, (25011/200000)⟩⟩, ⟨.polynomial 19, [11, 52, 86, 63, 33], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [63, 83, 59, 88, 62, 85, 15], ⟨37, true, (196509/1000000)⟩⟩, ⟨.polynomial 21, [50, 11, 58, 78, 61, 77, 23], ⟨249, true, (321179/1000000)⟩⟩, ⟨.polynomial 22, [65, 70, 51, 81, 62, 72, 22], ⟨257, true, (71839/500000)⟩⟩, ⟨.polynomial 23, [98, 71, 91, 1, 95, 9, 43], ⟨457, true, (11873/100000)⟩⟩]
def state2 : List Endpoint := [⟨457, true, (11873/100000)⟩, ⟨257, true, (71839/500000)⟩, ⟨249, true, (321179/1000000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨147, true, (25011/200000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨68, true, (128497/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 66, 90, 71, 97, 67, 42], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 25, [98, 65, 87, 72, 96, 67, 43], ⟨469, true, (98519/1000000)⟩⟩, ⟨.polynomial 26, [102, 52, 68, 91, 95, 64, 22], ⟨157, true, (196509/1000000)⟩⟩, ⟨.polynomial 27, [103, 51, 7, 90, 19, 55, 39], ⟨367, true, (47159/500000)⟩⟩, ⟨.polynomial 28, [75, 54, 63, 0, 71, 59, 32], ⟨567, true, (100031/1000000)⟩⟩, ⟨.polynomial 29, [108, 56, 89, 90, 105, 77, 50], ⟨379, true, (71839/500000)⟩⟩, ⟨.polynomial 30, [107, 98, 7], ⟨25, true, (164839/500000)⟩⟩, ⟨.polynomial 31, [49, 22, 73], ⟨56, false, (551331/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, false, (551331/1000000)⟩, ⟨25, true, (164839/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨469, true, (98519/1000000)⟩, ⟨146, true, (142553/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨56, false, (551331/1000000)⟩, ⟨25, true, (164839/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨567, true, (100031/1000000)⟩, ⟨367, true, (47159/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨469, true, (98519/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨457, true, (11873/100000)⟩, ⟨257, true, (71839/500000)⟩, ⟨37, true, (196509/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨147, true, (25011/200000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨68, true, (128497/1000000)⟩, ⟨569, true, (102863/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨59, true, (103239/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (58041/250000)⟩, ⟨26, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 68, 70, 74, 75, 76, 78, 79, 80, 82, 84, 86, 87, 89, 90, 93, 95, 96, 97, 98, 99, 100, 104, 105, 108, 109, 110, 111] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [38, 10, 73], ⟨357, false, (293493/500000)⟩⟩, ⟨.polynomial 33, [75, 74, 9], ⟨45, true, (30473/100000)⟩⟩, ⟨.polynomial 34, [75, 70, 5], ⟨56, true, (286031/1000000)⟩⟩, ⟨.polynomial 35, [16, 65, 58], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 36, [22, 8, 53], ⟨347, true, (75067/250000)⟩⟩, ⟨.polynomial 37, [23, 58, 11], ⟨349, true, (304469/1000000)⟩⟩, ⟨.polynomial 38, [61, 59, 21], ⟨359, true, (288863/1000000)⟩⟩, ⟨.polynomial 39, [61, 11, 53], ⟨136, true, (140159/500000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (140159/500000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨349, true, (304469/1000000)⟩, ⟨347, true, (75067/250000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨56, true, (286031/1000000)⟩, ⟨45, true, (30473/100000)⟩, ⟨357, false, (293493/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [62, 10, 53], ⟨139, true, (164839/500000)⟩⟩, ⟨.polynomial 41, [80, 9], ⟨15, true, (128637/1000000)⟩⟩, ⟨.polynomial 42, [0], ⟨13, true, (128637/1000000)⟩⟩, ⟨.polynomial 43, [69], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 44, [68], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [53, 73, 80, 90, 89, 9, 6], ⟨357, true, (354323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [54, 74, 81, 91, 12, 79, 64], ⟨457, true, (157263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [55, 75, 82, 92, 12, 77, 30], ⟨567, true, (62891/500000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (62891/500000)⟩, ⟨457, true, (157263/1000000)⟩, ⟨357, true, (354323/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨139, true, (164839/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [55, 34, 91, 35, 33, 9, 66], ⟨569, true, (116139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [55, 72, 14, 36, 55], ⟨36, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [56, 73, 15, 37, 55, 51], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 74, 16, 38, 8, 41], ⟨136, false, (96763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [58, 75, 17, 39, 10, 76], ⟨156, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [59, 76, 18, 40, 93, 32], ⟨568, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [60, 8, 95, 32, 61, 9], ⟨347, false, (314631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 9, 96, 33, 92, 14, 70], ⟨179, true, (3691/31250)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (3691/31250)⟩, ⟨347, false, (314631/500000)⟩, ⟨568, true, (4221/40000)⟩, ⟨156, true, (1921/8000)⟩, ⟨136, false, (96763/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨36, false, (62183/125000)⟩, ⟨569, true, (116139/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [59, 9, 97, 98, 56, 75], ⟨578, false, (124051/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [25, 9, 93, 98, 104, 21, 38], ⟨237, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 4, 40, 23, 105, 22, 92], ⟨236, true, (60857/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [8, 73, 95, 97, 44, 74, 10], ⟨579, true, (98261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [58, 83, 90, 1, 88, 30, 0], ⟨679, true, (100109/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [54, 5, 89, 90, 2, 21, 82], ⟨367, true, (64579/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [54, 37, 22, 48, 17, 18], ⟨456, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [55, 43, 85, 26, 18, 19], ⟨457, false, (273533/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨367, true, (64579/500000)⟩, ⟨679, true, (100109/1000000)⟩, ⟨579, true, (98261/1000000)⟩, ⟨236, true, (60857/500000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (124051/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 44, 86, 27, 25, 82, 79], ⟨579, true, (24189/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [10, 82, 3, 51, 26, 83, 0], ⟨569, true, (126963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [57, 40, 87, 52, 8, 97, 94], ⟨267, true, (59003/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [57, 14, 27, 90, 73, 25], ⟨56, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [58, 15, 28, 91, 95, 94], ⟨346, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [59, 42, 91, 23, 116, 38, 115], ⟨27, true, (3691/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [37, 22, 8, 93, 95, 89, 86], ⟨468, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 85, 9, 93, 97, 46], ⟨147, true, (40201/250000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨27, true, (3691/31250)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨267, true, (59003/500000)⟩, ⟨569, true, (126963/1000000)⟩, ⟨579, true, (24189/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨147, true, (40201/250000)⟩, ⟨468, true, (122469/1000000)⟩, ⟨27, true, (3691/31250)⟩, ⟨346, true, (22627/200000)⟩, ⟨56, false, (61191/125000)⟩, ⟨267, true, (59003/500000)⟩, ⟨569, true, (126963/1000000)⟩, ⟨457, false, (273533/1000000)⟩, ⟨456, false, (26017/125000)⟩, ⟨367, true, (64579/500000)⟩, ⟨679, true, (100109/1000000)⟩, ⟨237, true, (63851/500000)⟩, ⟨578, false, (124051/200000)⟩, ⟨179, true, (3691/31250)⟩, ⟨568, true, (4221/40000)⟩, ⟨136, false, (96763/200000)⟩, ⟨36, false, (62183/125000)⟩, ⟨567, true, (62891/500000)⟩, ⟨457, true, (157263/1000000)⟩, ⟨357, true, (354323/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (128637/1000000)⟩, ⟨15, true, (128637/1000000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨349, true, (304469/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨357, false, (293493/500000)⟩, ⟨379, true, (71839/500000)⟩, ⟨157, true, (196509/1000000)⟩, ⟨469, true, (98519/1000000)⟩, ⟨257, true, (71839/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 18, 20, 22, 24, 25, 26, 28, 29, 30, 33, 34, 36, 39, 42, 45, 46, 49, 51, 56, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 54, 9, 61, 24, 32, 29], ⟨479, true, (71647/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 55, 10, 62, 24, 56, 7], ⟨579, true, (137177/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [14, 55, 16, 19, 27, 13, 72], ⟨236, true, (128271/1000000)⟩⟩, ⟨.polynomial 0, [75, 12], ⟨35, true, (45563/62500)⟩⟩, ⟨.polynomial 1, [21, 58], ⟨135, true, (11338/15625)⟩⟩, ⟨.polynomial 45, [7, 80, 35], ⟨25, true, (35479/100000)⟩⟩, ⟨.polynomial 46, [82, 81, 24], ⟨45, true, (343263/1000000)⟩⟩, ⟨.polynomial 47, [83, 78, 6], ⟨49, true, (164647/500000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (164647/500000)⟩, ⟨45, true, (343263/1000000)⟩, ⟨25, true, (35479/100000)⟩, ⟨135, true, (11338/15625)⟩, ⟨35, true, (45563/62500)⟩, ⟨236, true, (128271/1000000)⟩, ⟨579, true, (137177/1000000)⟩, ⟨479, true, (71647/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [83, 80, 25], ⟨56, true, (155891/500000)⟩⟩, ⟨.polynomial 49, [81, 80, 19], ⟨69, true, (286109/1000000)⟩⟩, ⟨.polynomial 50, [7, 77, 72], ⟨235, true, (314271/1000000)⟩⟩, ⟨.polynomial 51, [79, 16, 67], ⟨247, true, (152003/500000)⟩⟩, ⟨.polynomial 52, [15, 21, 68], ⟨347, true, (335293/1000000)⟩⟩, ⟨.polynomial 53, [75, 73, 19], ⟨359, true, (312963/1000000)⟩⟩, ⟨.polynomial 54, [75, 23, 68], ⟨136, true, (157579/500000)⟩⟩, ⟨.polynomial 55, [76, 42, 28], ⟨139, true, (35479/100000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (35479/100000)⟩, ⟨136, true, (157579/500000)⟩, ⟨359, true, (312963/1000000)⟩, ⟨347, true, (335293/1000000)⟩, ⟨247, true, (152003/500000)⟩, ⟨235, true, (314271/1000000)⟩, ⟨69, true, (286109/1000000)⟩, ⟨56, true, (155891/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [72, 17, 69], ⟨478, true, (308469/1000000)⟩⟩, ⟨.polynomial 57, [34, 31, 70], ⟨578, true, (324307/1000000)⟩⟩, ⟨.polynomial 6, [97, 13, 39, 7, 65], ⟨123, true, (30779/250000)⟩⟩, ⟨.polynomial 7, [98, 50, 15, 89, 61], ⟨38, true, (102107/1000000)⟩⟩, ⟨.polynomial 8, [16, 5, 41, 82, 55], ⟨36, true, (11031/40000)⟩⟩, ⟨.polynomial 9, [2, 84, 91, 85, 55], ⟨234, true, (110133/1000000)⟩⟩, ⟨.polynomial 9, [3, 85, 92, 86, 65], ⟨138, true, (5757/50000)⟩⟩, ⟨.polynomial 10, [88, 8, 87, 85, 58], ⟨346, true, (23609/200000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (23609/200000)⟩, ⟨138, true, (5757/50000)⟩, ⟨234, true, (110133/1000000)⟩, ⟨36, true, (11031/40000)⟩, ⟨38, true, (102107/1000000)⟩, ⟨123, true, (30779/250000)⟩, ⟨578, true, (324307/1000000)⟩, ⟨478, true, (308469/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [15, 55, 98, 86, 71], ⟨568, true, (27099/250000)⟩⟩, ⟨.polynomial 58, [18, 80, 47, 82, 45], ⟨59, true, (7171/50000)⟩⟩, ⟨.polynomial 59, [59, 34, 103, 93, 17], ⟨246, false, (61743/200000)⟩⟩, ⟨.polynomial 60, [103, 57, 102, 15, 34], ⟨27, true, (15221/100000)⟩⟩, ⟨.polynomial 61, [104, 47, 103, 15, 35], ⟨37, true, (117233/500000)⟩⟩, ⟨.polynomial 62, [105, 57, 104, 29, 36], ⟨17, true, (30371/250000)⟩⟩, ⟨.polynomial 63, [106, 12, 105, 13, 37], ⟨78, true, (215141/1000000)⟩⟩, ⟨.polynomial 19, [11, 89, 105, 94, 76], ⟨358, true, (3933/40000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (3933/40000)⟩, ⟨78, true, (215141/1000000)⟩, ⟨17, true, (30371/250000)⟩, ⟨37, true, (117233/500000)⟩, ⟨27, true, (15221/100000)⟩, ⟨246, false, (61743/200000)⟩, ⟨59, true, (7171/50000)⟩, ⟨568, true, (27099/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [87, 3, 16, 107, 18, 2, 67], ⟨79, true, (1059/10000)⟩⟩, ⟨.polynomial 65, [29, 99, 19, 5, 7, 44, 79], ⟨257, true, (19919/125000)⟩⟩, ⟨.polynomial 25, [111, 20, 24, 99, 26, 96, 81], ⟨469, true, (108461/1000000)⟩⟩, ⟨.polynomial 66, [89, 100, 91, 30, 35, 97, 61], ⟨146, true, (160011/1000000)⟩⟩, ⟨.polynomial 67, [115, 64, 25, 6, 30, 97, 83], ⟨127, true, (102053/1000000)⟩⟩, ⟨.polynomial 26, [33, 91, 99, 7, 28, 98, 53], ⟨157, true, (43457/200000)⟩⟩, ⟨.polynomial 68, [31, 91, 113, 39, 114, 13, 45], ⟨68, true, (122/625)⟩⟩, ⟨.polynomial 29, [118, 37, 28, 6, 35, 105, 89], ⟨379, true, (8249/50000)⟩⟩]
def state13 : List Endpoint := [⟨379, true, (8249/50000)⟩, ⟨68, true, (122/625)⟩, ⟨157, true, (43457/200000)⟩, ⟨127, true, (102053/1000000)⟩, ⟨146, true, (160011/1000000)⟩, ⟨469, true, (108461/1000000)⟩, ⟨257, true, (19919/125000)⟩, ⟨79, true, (1059/10000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨379, true, (8249/50000)⟩, ⟨68, true, (122/625)⟩, ⟨157, true, (43457/200000)⟩, ⟨127, true, (102053/1000000)⟩, ⟨146, true, (160011/1000000)⟩, ⟨469, true, (108461/1000000)⟩, ⟨257, true, (19919/125000)⟩, ⟨79, true, (1059/10000)⟩, ⟨358, true, (3933/40000)⟩, ⟨78, true, (215141/1000000)⟩, ⟨17, true, (30371/250000)⟩, ⟨37, true, (117233/500000)⟩, ⟨27, true, (15221/100000)⟩, ⟨246, false, (61743/200000)⟩, ⟨568, true, (27099/250000)⟩, ⟨346, true, (23609/200000)⟩, ⟨138, true, (5757/50000)⟩, ⟨234, true, (110133/1000000)⟩, ⟨36, true, (11031/40000)⟩, ⟨478, true, (308469/1000000)⟩, ⟨136, true, (157579/500000)⟩, ⟨359, true, (312963/1000000)⟩, ⟨247, true, (152003/500000)⟩, ⟨235, true, (314271/1000000)⟩, ⟨56, true, (155891/500000)⟩, ⟨45, true, (343263/1000000)⟩, ⟨135, true, (11338/15625)⟩, ⟨35, true, (45563/62500)⟩, ⟨579, true, (137177/1000000)⟩, ⟨56, false, (61191/125000)⟩, ⟨267, true, (59003/500000)⟩, ⟨569, true, (126963/1000000)⟩, ⟨179, true, (3691/31250)⟩, ⟨136, false, (96763/200000)⟩, ⟨567, true, (62891/500000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 25, 26, 28, 29, 31, 33, 35, 36, 38, 44, 45, 46, 53, 55, 57, 60, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [12, 75, 6], ⟨25, true, (202281/500000)⟩⟩, ⟨.polynomial 31, [49, 25, 64], ⟨36, false, (471713/1000000)⟩⟩, ⟨.polynomial 32, [50, 13, 77], ⟨357, false, (549029/1000000)⟩⟩, ⟨.polynomial 69, [14, 10, 3], ⟨39, true, (252673/500000)⟩⟩, ⟨.polynomial 70, [14, 76, 59], ⟨16, true, (76871/250000)⟩⟩, ⟨.polynomial 71, [8, 35, 60], ⟨126, true, (313059/1000000)⟩⟩, ⟨.polynomial 40, [68, 6, 38], ⟨139, true, (94023/250000)⟩⟩, ⟨.polynomial 72, [41, 21, 61], ⟨578, true, (163589/500000)⟩⟩]
def state14 : List Endpoint := [⟨578, true, (163589/500000)⟩, ⟨139, true, (94023/250000)⟩, ⟨126, true, (313059/1000000)⟩, ⟨16, true, (76871/250000)⟩, ⟨39, true, (252673/500000)⟩, ⟨357, false, (549029/1000000)⟩, ⟨36, false, (471713/1000000)⟩, ⟨25, true, (202281/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [3, 41], ⟨13, true, (162063/1000000)⟩⟩, ⟨.polynomial 41, [4, 38], ⟨15, true, (80173/500000)⟩⟩, ⟨.polynomial 44, [36], ⟨345, false, (4287/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [61, 78, 18, 23, 38, 34, 32], ⟨357, true, (190213/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [62, 79, 19, 24, 37, 82, 70], ⟨457, true, (83829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [63, 80, 20, 25, 37, 81, 44], ⟨567, true, (137331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [62, 77, 38, 32, 5, 51], ⟨136, false, (454517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [63, 78, 39, 33, 5, 41], ⟨156, true, (275131/1000000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (275131/1000000)⟩, ⟨136, false, (454517/1000000)⟩, ⟨567, true, (137331/1000000)⟩, ⟨457, true, (83829/500000)⟩, ⟨357, true, (190213/500000)⟩, ⟨345, false, (4287/15625)⟩, ⟨15, true, (80173/500000)⟩, ⟨13, true, (162063/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [64, 79, 40, 34, 90, 24], ⟨568, true, (27153/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [65, 5, 92, 28, 65], ⟨37, false, (403069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [66, 6, 93, 29, 67, 7], ⟨347, false, (298899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 7, 94, 30, 92, 12, 75], ⟨179, true, (123037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 3, 21, 44, 99, 43, 91], ⟨236, true, (71139/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 13, 30, 96, 100, 44, 92], ⟨237, true, (9207/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [66, 85, 90, 1, 89, 22, 50], ⟨679, true, (110237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 27, 17, 92, 94, 87, 39], ⟨368, true, (95349/1000000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (95349/1000000)⟩, ⟨679, true, (110237/1000000)⟩, ⟨237, true, (9207/62500)⟩, ⟨236, true, (71139/500000)⟩, ⟨179, true, (123037/1000000)⟩, ⟨347, false, (298899/500000)⟩, ⟨37, false, (403069/1000000)⟩, ⟨568, true, (27153/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [63, 4, 91, 27, 3, 44, 85], ⟨367, true, (139429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [6, 82, 0, 40, 46, 83, 53], ⟨569, true, (135943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [64, 31, 87, 41, 4, 48, 93], ⟨267, true, (123797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [64, 11, 47, 90, 106, 26, 105], ⟨26, true, (205027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [65, 12, 48, 91, 76, 18], ⟨56, false, (451323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [66, 13, 49, 92, 18, 64], ⟨456, false, (46511/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [67, 32, 92, 18, 19, 65], ⟨457, false, (265691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [28, 17, 6, 94, 95, 90, 50], ⟨468, true, (64749/500000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (64749/500000)⟩, ⟨457, false, (265691/1000000)⟩, ⟨456, false, (46511/250000)⟩, ⟨56, false, (451323/1000000)⟩, ⟨26, true, (205027/1000000)⟩, ⟨267, true, (123797/1000000)⟩, ⟨569, true, (135943/1000000)⟩, ⟨367, true, (139429/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨468, true, (64749/500000)⟩, ⟨457, false, (265691/1000000)⟩, ⟨456, false, (46511/250000)⟩, ⟨56, false, (451323/1000000)⟩, ⟨26, true, (205027/1000000)⟩, ⟨267, true, (123797/1000000)⟩, ⟨569, true, (135943/1000000)⟩, ⟨367, true, (139429/1000000)⟩, ⟨368, true, (95349/1000000)⟩, ⟨679, true, (110237/1000000)⟩, ⟨237, true, (9207/62500)⟩, ⟨236, true, (71139/500000)⟩, ⟨179, true, (123037/1000000)⟩, ⟨37, false, (403069/1000000)⟩, ⟨568, true, (27153/250000)⟩, ⟨136, false, (454517/1000000)⟩, ⟨567, true, (137331/1000000)⟩, ⟨457, true, (83829/500000)⟩, ⟨357, true, (190213/500000)⟩, ⟨345, false, (4287/15625)⟩, ⟨15, true, (80173/500000)⟩, ⟨13, true, (162063/1000000)⟩, ⟨39, true, (252673/500000)⟩, ⟨357, false, (549029/1000000)⟩, ⟨36, false, (471713/1000000)⟩, ⟨25, true, (202281/500000)⟩, ⟨379, true, (8249/50000)⟩, ⟨157, true, (43457/200000)⟩, ⟨146, true, (160011/1000000)⟩, ⟨257, true, (19919/125000)⟩, ⟨79, true, (1059/10000)⟩, ⟨358, true, (3933/40000)⟩, ⟨246, false, (61743/200000)⟩, ⟨346, true, (23609/200000)⟩, ⟨234, true, (110133/1000000)⟩, ⟨359, true, (312963/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40, 45, 47, 49, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [15, 55, 7, 62, 34, 43, 32], ⟨247, false, (558443/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 56, 8, 63, 66, 29], ⟨147, true, (174741/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 57, 9, 64, 37, 58, 8], ⟨579, true, (146793/1000000)⟩⟩, ⟨.polynomial 0, [75, 10], ⟨35, true, (739279/1000000)⟩⟩, ⟨.polynomial 1, [20, 59], ⟨135, true, (737181/1000000)⟩⟩, ⟨.polynomial 2, [9, 82, 74], ⟨24, true, (391027/1000000)⟩⟩, ⟨.polynomial 46, [82, 81, 23], ⟨45, true, (176829/500000)⟩⟩, ⟨.polynomial 48, [82, 79, 23], ⟨56, true, (323331/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (323331/1000000)⟩, ⟨45, true, (176829/500000)⟩, ⟨24, true, (391027/1000000)⟩, ⟨135, true, (737181/1000000)⟩, ⟨35, true, (739279/1000000)⟩, ⟨579, true, (146793/1000000)⟩, ⟨147, true, (174741/1000000)⟩, ⟨247, false, (558443/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [80, 38, 17], ⟨69, true, (309137/1000000)⟩⟩, ⟨.polynomial 50, [20, 77, 72], ⟨235, true, (164139/500000)⟩⟩, ⟨.polynomial 51, [79, 15, 67], ⟨247, true, (309797/1000000)⟩⟩, ⟨.polynomial 52, [44, 18, 68], ⟨347, true, (175237/500000)⟩⟩, ⟨.polynomial 53, [75, 73, 18], ⟨359, true, (321943/1000000)⟩⟩, ⟨.polynomial 54, [75, 20, 68], ⟨136, true, (325429/1000000)⟩⟩, ⟨.polynomial 55, [76, 40, 26], ⟨139, true, (381017/1000000)⟩⟩, ⟨.polynomial 56, [72, 15, 69], ⟨478, true, (157749/500000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (157749/500000)⟩, ⟨139, true, (381017/1000000)⟩, ⟨136, true, (325429/1000000)⟩, ⟨359, true, (321943/1000000)⟩, ⟨347, true, (175237/500000)⟩, ⟨247, true, (309797/1000000)⟩, ⟨235, true, (164139/500000)⟩, ⟨69, true, (309137/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [32, 30, 70], ⟨578, true, (338943/1000000)⟩⟩, ⟨.polynomial 7, [96, 48, 13, 88, 62], ⟨38, true, (2069/20000)⟩⟩, ⟨.polynomial 8, [14, 4, 39, 81, 56], ⟨36, true, (145839/500000)⟩⟩, ⟨.polynomial 74, [1, 80, 41, 27, 43], ⟨389, true, (61271/500000)⟩⟩, ⟨.polynomial 10, [86, 6, 85, 83, 58], ⟨346, true, (29873/250000)⟩⟩, ⟨.polynomial 12, [13, 52, 95, 84, 70], ⟨568, true, (109907/1000000)⟩⟩, ⟨.polynomial 58, [15, 78, 42, 80, 58], ⟨59, true, (19527/125000)⟩⟩, ⟨.polynomial 75, [68, 59, 64, 42, 18], ⟨245, false, (156237/250000)⟩⟩]
def state20 : List Endpoint := [⟨245, false, (156237/250000)⟩, ⟨59, true, (19527/125000)⟩, ⟨568, true, (109907/1000000)⟩, ⟨346, true, (29873/250000)⟩, ⟨389, true, (61271/500000)⟩, ⟨36, true, (145839/500000)⟩, ⟨38, true, (2069/20000)⟩, ⟨578, true, (338943/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [61, 26, 101, 92, 16], ⟨246, false, (263251/1000000)⟩⟩, ⟨.polynomial 60, [101, 54, 100, 14, 26], ⟨27, true, (20527/125000)⟩⟩, ⟨.polynomial 61, [102, 44, 101, 14, 27], ⟨37, true, (255837/1000000)⟩⟩, ⟨.polynomial 61, [103, 45, 102, 15, 40], ⟨457, true, (527/3125)⟩⟩, ⟨.polynomial 62, [104, 55, 103, 26, 29], ⟨17, true, (137221/1000000)⟩⟩, ⟨.polynomial 63, [105, 12, 104, 13, 30], ⟨78, true, (114537/500000)⟩⟩, ⟨.polynomial 19, [12, 89, 104, 94, 77], ⟨358, true, (98491/1000000)⟩⟩, ⟨.polynomial 64, [87, 4, 16, 106, 18, 2, 69], ⟨79, true, (4719/40000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (4719/40000)⟩, ⟨358, true, (98491/1000000)⟩, ⟨78, true, (114537/500000)⟩, ⟨17, true, (137221/1000000)⟩, ⟨457, true, (527/3125)⟩, ⟨37, true, (255837/1000000)⟩, ⟨27, true, (20527/125000)⟩, ⟨246, false, (263251/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [28, 99, 19, 6, 9, 42, 80], ⟨257, true, (1077/6250)⟩⟩, ⟨.polynomial 66, [88, 99, 90, 28, 31, 96, 56], ⟨146, true, (175391/1000000)⟩⟩, ⟨.polynomial 76, [90, 13, 19, 94, 21, 0, 72], ⟨469, true, (14691/125000)⟩⟩, ⟨.polynomial 67, [114, 62, 25, 6, 60, 97, 84], ⟨127, true, (58687/500000)⟩⟩, ⟨.polynomial 26, [32, 91, 99, 7, 28, 98, 60], ⟨157, true, (236551/1000000)⟩⟩, ⟨.polynomial 68, [30, 91, 112, 37, 113, 15, 38], ⟨68, true, (20759/100000)⟩⟩, ⟨.polynomial 77, [117, 44, 28, 29, 63, 99, 87], ⟨269, true, (43283/250000)⟩⟩, ⟨.polynomial 29, [118, 36, 29, 7, 35, 106, 90], ⟨379, true, (35111/200000)⟩⟩]
def state22 : List Endpoint := [⟨379, true, (35111/200000)⟩, ⟨269, true, (43283/250000)⟩, ⟨68, true, (20759/100000)⟩, ⟨157, true, (236551/1000000)⟩, ⟨127, true, (58687/500000)⟩, ⟨469, true, (14691/125000)⟩, ⟨146, true, (175391/1000000)⟩, ⟨257, true, (1077/6250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨379, true, (35111/200000)⟩, ⟨269, true, (43283/250000)⟩, ⟨68, true, (20759/100000)⟩, ⟨157, true, (236551/1000000)⟩, ⟨127, true, (58687/500000)⟩, ⟨469, true, (14691/125000)⟩, ⟨146, true, (175391/1000000)⟩, ⟨257, true, (1077/6250)⟩, ⟨79, true, (4719/40000)⟩, ⟨358, true, (98491/1000000)⟩, ⟨78, true, (114537/500000)⟩, ⟨17, true, (137221/1000000)⟩, ⟨457, true, (527/3125)⟩, ⟨37, true, (255837/1000000)⟩, ⟨27, true, (20527/125000)⟩, ⟨246, false, (263251/1000000)⟩, ⟨245, false, (156237/250000)⟩, ⟨568, true, (109907/1000000)⟩, ⟨346, true, (29873/250000)⟩, ⟨389, true, (61271/500000)⟩, ⟨36, true, (145839/500000)⟩, ⟨478, true, (157749/500000)⟩, ⟨136, true, (325429/1000000)⟩, ⟨359, true, (321943/1000000)⟩, ⟨247, true, (309797/1000000)⟩, ⟨235, true, (164139/500000)⟩, ⟨56, true, (323331/1000000)⟩, ⟨45, true, (176829/500000)⟩, ⟨24, true, (391027/1000000)⟩, ⟨135, true, (737181/1000000)⟩, ⟨35, true, (739279/1000000)⟩, ⟨579, true, (146793/1000000)⟩, ⟨147, true, (174741/1000000)⟩, ⟨247, false, (558443/1000000)⟩, ⟨457, false, (265691/1000000)⟩, ⟨456, false, (46511/250000)⟩, ⟨56, false, (451323/1000000)⟩, ⟨569, true, (135943/1000000)⟩, ⟨179, true, (123037/1000000)⟩, ⟨567, true, (137331/1000000)⟩, ⟨345, false, (4287/15625)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 46, 52, 56, 59, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 78, [28, 31, 73, 8, 27, 70, 54], ⟨479, true, (89279/500000)⟩⟩, ⟨.polynomial 30, [15, 79, 8], ⟨25, true, (13423/31250)⟩⟩, ⟨.polynomial 79, [54, 29, 42], ⟨34, false, (159441/200000)⟩⟩, ⟨.polynomial 31, [55, 29, 69], ⟨36, false, (115041/250000)⟩⟩, ⟨.polynomial 32, [56, 17, 82], ⟨357, false, (263829/500000)⟩⟩, ⟨.polynomial 69, [18, 13, 5], ⟨39, true, (549367/1000000)⟩⟩, ⟨.polynomial 80, [86, 42, 41], ⟨45, false, (544367/1000000)⟩⟩, ⟨.polynomial 33, [86, 85, 19], ⟨45, true, (4433/12500)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (4433/12500)⟩, ⟨45, false, (544367/1000000)⟩, ⟨39, true, (549367/1000000)⟩, ⟨357, false, (263829/500000)⟩, ⟨36, false, (115041/250000)⟩, ⟨34, false, (159441/200000)⟩, ⟨25, true, (13423/31250)⟩, ⟨479, true, (89279/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 81, [87, 19, 40], ⟨14, true, (202481/500000)⟩⟩, ⟨.polynomial 70, [20, 84, 67], ⟨16, true, (323221/1000000)⟩⟩, ⟨.polynomial 82, [14, 80, 48], ⟨129, true, (333411/1000000)⟩⟩, ⟨.polynomial 83, [54, 77, 33], ⟨156, false, (229033/500000)⟩⟩, ⟨.polynomial 40, [77, 12, 50], ⟨139, true, (48949/125000)⟩⟩, ⟨.polynomial 72, [52, 30, 70], ⟨578, true, (170119/500000)⟩⟩, ⟨.polynomial 84, [5, 7], ⟨15, true, (18947/100000)⟩⟩, ⟨.polynomial 85, [40, 31], ⟨234, true, (127733/1000000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (127733/1000000)⟩, ⟨15, true, (18947/100000)⟩, ⟨578, true, (170119/500000)⟩, ⟨139, true, (48949/125000)⟩, ⟨156, false, (229033/500000)⟩, ⟨129, true, (333411/1000000)⟩, ⟨16, true, (323221/1000000)⟩, ⟨14, true, (202481/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 86, [50, 49], ⟨245, false, (292539/500000)⟩⟩, ⟨.polynomial 42, [2], ⟨13, true, (18947/100000)⟩⟩, ⟨.polynomial 44, [47], ⟨345, false, (262819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [73, 26, 97, 33, 95, 8, 78], ⟨179, true, (125403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [73, 90, 28, 34, 50, 45, 43], ⟨357, true, (24417/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 91, 29, 35, 13, 94, 82], ⟨457, true, (86699/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [75, 92, 30, 36, 48, 93, 59], ⟨567, true, (142467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [75, 89, 49, 43, 5, 66], ⟨136, false, (22003/50000)⟩⟩]
def state25 : List Endpoint := [⟨136, false, (22003/50000)⟩, ⟨567, true, (142467/1000000)⟩, ⟨457, true, (86699/500000)⟩, ⟨357, true, (24417/62500)⟩, ⟨179, true, (125403/1000000)⟩, ⟨345, false, (262819/1000000)⟩, ⟨13, true, (18947/100000)⟩, ⟨245, false, (292539/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [76, 90, 50, 44, 9, 53], ⟨156, true, (292043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [77, 91, 51, 45, 102, 34], ⟨568, true, (109969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 92, 52, 46, 102, 13, 85], ⟨169, true, (203147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [79, 6, 105, 40, 79], ⟨37, false, (392823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [80, 7, 106, 41, 25, 9], ⟨347, false, (278319/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 3, 31, 55, 111, 54, 103], ⟨236, true, (148723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [80, 16, 40, 108, 112, 55, 104], ⟨237, true, (15449/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [14, 94, 102, 103, 101, 30, 62], ⟨679, true, (2303/20000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (2303/20000)⟩, ⟨237, true, (15449/100000)⟩, ⟨236, true, (148723/1000000)⟩, ⟨347, false, (278319/500000)⟩, ⟨37, false, (392823/1000000)⟩, ⟨169, true, (203147/1000000)⟩, ⟨568, true, (109969/1000000)⟩, ⟨156, true, (292043/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 37, 33, 104, 106, 99, 51], ⟨368, true, (48067/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [78, 13, 103, 37, 3, 55, 97], ⟨367, true, (28539/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [5, 94, 0, 52, 57, 95, 65], ⟨569, true, (71399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [79, 40, 99, 53, 4, 59, 105], ⟨267, true, (6303/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [79, 11, 58, 102, 118, 34, 117], ⟨26, true, (4359/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [80, 12, 59, 103, 18, 78], ⟨456, false, (89/500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [81, 41, 103, 17, 19, 79], ⟨457, false, (261879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [34, 16, 5, 105, 106, 101, 60], ⟨468, true, (26443/200000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (26443/200000)⟩, ⟨457, false, (261879/1000000)⟩, ⟨456, false, (89/500)⟩, ⟨26, true, (4359/20000)⟩, ⟨267, true, (6303/50000)⟩, ⟨569, true, (71399/500000)⟩, ⟨367, true, (28539/200000)⟩, ⟨368, true, (48067/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨468, true, (26443/200000)⟩, ⟨457, false, (261879/1000000)⟩, ⟨456, false, (89/500)⟩, ⟨26, true, (4359/20000)⟩, ⟨267, true, (6303/50000)⟩, ⟨569, true, (71399/500000)⟩, ⟨367, true, (28539/200000)⟩, ⟨368, true, (48067/500000)⟩, ⟨679, true, (2303/20000)⟩, ⟨237, true, (15449/100000)⟩, ⟨236, true, (148723/1000000)⟩, ⟨37, false, (392823/1000000)⟩, ⟨169, true, (203147/1000000)⟩, ⟨568, true, (109969/1000000)⟩, ⟨136, false, (22003/50000)⟩, ⟨567, true, (142467/1000000)⟩, ⟨457, true, (86699/500000)⟩, ⟨357, true, (24417/62500)⟩, ⟨345, false, (262819/1000000)⟩, ⟨245, false, (292539/500000)⟩, ⟨234, true, (127733/1000000)⟩, ⟨15, true, (18947/100000)⟩, ⟨139, true, (48949/125000)⟩, ⟨156, false, (229033/500000)⟩, ⟨16, true, (323221/1000000)⟩, ⟨39, true, (549367/1000000)⟩, ⟨357, false, (263829/500000)⟩, ⟨36, false, (115041/250000)⟩, ⟨34, false, (159441/200000)⟩, ⟨25, true, (13423/31250)⟩, ⟨379, true, (35111/200000)⟩, ⟨157, true, (236551/1000000)⟩, ⟨146, true, (175391/1000000)⟩, ⟨257, true, (1077/6250)⟩, ⟨79, true, (4719/40000)⟩, ⟨358, true, (98491/1000000)⟩, ⟨246, false, (263251/1000000)⟩, ⟨346, true, (29873/250000)⟩, ⟨359, true, (321943/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 30, 34, 35, 36, 37, 38, 40, 43, 46, 47, 48, 49, 55, 58, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [14, 56, 6, 63, 20, 45, 36], ⟨247, false, (534667/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,1, false⟩, [15, 57, 7, 64, 15], ⟨137, false, (40873/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 58, 8, 65, 68, 34], ⟨147, true, (45933/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 59, 9, 66, 41, 60, 8], ⟨579, true, (151907/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 60, 10, 67, 26, 16], ⟨179, true, (125689/1000000)⟩⟩, ⟨.polynomial 0, [78, 11], ⟨35, true, (148509/200000)⟩⟩, ⟨.polynomial 1, [21, 62], ⟨135, true, (742317/1000000)⟩⟩, ⟨.polynomial 2, [10, 85, 77], ⟨24, true, (8079/20000)⟩⟩]
def state28 : List Endpoint := [⟨24, true, (8079/20000)⟩, ⟨135, true, (742317/1000000)⟩, ⟨35, true, (148509/200000)⟩, ⟨179, true, (125689/1000000)⟩, ⟨579, true, (151907/1000000)⟩, ⟨147, true, (45933/250000)⟩, ⟨137, false, (40873/200000)⟩, ⟨247, false, (534667/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [85, 84, 24], ⟨45, true, (179699/500000)⟩⟩, ⟨.polynomial 48, [85, 82, 24], ⟨56, true, (328467/1000000)⟩⟩, ⟨.polynomial 49, [83, 44, 18], ⟨69, true, (2609/8000)⟩⟩, ⟨.polynomial 50, [21, 80, 75], ⟨235, true, (334723/1000000)⟩⟩, ⟨.polynomial 51, [82, 16, 70], ⟨247, true, (15603/50000)⟩⟩, ⟨.polynomial 52, [50, 19, 71], ⟨347, true, (355187/1000000)⟩⟩, ⟨.polynomial 53, [78, 76, 19], ⟨359, true, (164399/500000)⟩⟩, ⟨.polynomial 54, [78, 21, 71], ⟨136, true, (65739/200000)⟩⟩]
def state29 : List Endpoint := [⟨136, true, (65739/200000)⟩, ⟨359, true, (164399/500000)⟩, ⟨347, true, (355187/1000000)⟩, ⟨247, true, (15603/50000)⟩, ⟨235, true, (334723/1000000)⟩, ⟨69, true, (2609/8000)⟩, ⟨56, true, (328467/1000000)⟩, ⟨45, true, (179699/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 55, [79, 46, 11], ⟨139, true, (98561/250000)⟩⟩, ⟨.polynomial 56, [75, 17, 72], ⟨478, true, (63643/200000)⟩⟩, ⟨.polynomial 57, [33, 31, 73], ⟨578, true, (86359/250000)⟩⟩, ⟨.polynomial 7, [99, 54, 13, 91, 66], ⟨38, true, (51937/500000)⟩⟩, ⟨.polynomial 87, [14, 85, 0, 87, 48], ⟨358, true, (25679/250000)⟩⟩, ⟨.polynomial 74, [1, 83, 46, 28, 48], ⟨389, true, (67881/500000)⟩⟩, ⟨.polynomial 10, [89, 6, 88, 86, 63], ⟨346, true, (7497/62500)⟩⟩, ⟨.polynomial 12, [13, 2, 98, 87, 73], ⟨568, true, (112129/1000000)⟩⟩]
def state30 : List Endpoint := [⟨568, true, (112129/1000000)⟩, ⟨346, true, (7497/62500)⟩, ⟨389, true, (67881/500000)⟩, ⟨358, true, (25679/250000)⟩, ⟨38, true, (51937/500000)⟩, ⟨578, true, (86359/250000)⟩, ⟨478, true, (63643/200000)⟩, ⟨139, true, (98561/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [15, 81, 45, 83, 63], ⟨59, true, (41703/250000)⟩⟩, ⟨.polynomial 88, [88, 37, 8, 81, 39], ⟨179, true, (126249/1000000)⟩⟩, ⟨.polynomial 59, [66, 28, 104, 95, 16], ⟨246, false, (30849/125000)⟩⟩, ⟨.polynomial 89, [17, 11, 51, 91, 50], ⟨36, true, (301321/1000000)⟩⟩, ⟨.polynomial 60, [105, 61, 104, 15, 29], ⟨27, true, (34403/200000)⟩⟩, ⟨.polynomial 61, [106, 46, 105, 15, 30], ⟨37, true, (264873/1000000)⟩⟩, ⟨.polynomial 61, [107, 47, 106, 16, 41], ⟨457, true, (8829/50000)⟩⟩, ⟨.polynomial 61, [42, 32, 108, 48, 17], ⟨57, false, (187337/1000000)⟩⟩]
def state31 : List Endpoint := [⟨57, false, (187337/1000000)⟩, ⟨457, true, (8829/50000)⟩, ⟨37, true, (264873/1000000)⟩, ⟨27, true, (34403/200000)⟩, ⟨36, true, (301321/1000000)⟩, ⟨246, false, (30849/125000)⟩, ⟨179, true, (126249/1000000)⟩, ⟨59, true, (41703/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [109, 63, 108, 29, 33], ⟨17, true, (149253/1000000)⟩⟩, ⟨.polynomial 63, [110, 14, 109, 15, 34], ⟨78, true, (235679/1000000)⟩⟩, ⟨.polynomial 64, [91, 4, 17, 110, 19, 1, 75], ⟨79, true, (31481/250000)⟩⟩, ⟨.polynomial 65, [29, 103, 20, 6, 10, 44, 84], ⟨257, true, (45091/250000)⟩⟩, ⟨.polynomial 66, [92, 103, 94, 29, 33, 100, 62], ⟨146, true, (23123/125000)⟩⟩, ⟨.polynomial 76, [94, 14, 20, 98, 22, 0, 78], ⟨469, true, (123951/1000000)⟩⟩, ⟨.polynomial 67, [118, 69, 26, 5, 67, 101, 88], ⟨127, true, (15959/125000)⟩⟩, ⟨.polynomial 26, [33, 95, 103, 6, 29, 102, 66], ⟨157, true, (246617/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (246617/1000000)⟩, ⟨127, true, (15959/125000)⟩, ⟨469, true, (123951/1000000)⟩, ⟨146, true, (23123/125000)⟩, ⟨257, true, (45091/250000)⟩, ⟨79, true, (31481/250000)⟩, ⟨78, true, (235679/1000000)⟩, ⟨17, true, (149253/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨157, true, (246617/1000000)⟩, ⟨127, true, (15959/125000)⟩, ⟨469, true, (123951/1000000)⟩, ⟨146, true, (23123/125000)⟩, ⟨257, true, (45091/250000)⟩, ⟨79, true, (31481/250000)⟩, ⟨78, true, (235679/1000000)⟩, ⟨17, true, (149253/1000000)⟩, ⟨57, false, (187337/1000000)⟩, ⟨457, true, (8829/50000)⟩, ⟨37, true, (264873/1000000)⟩, ⟨27, true, (34403/200000)⟩, ⟨36, true, (301321/1000000)⟩, ⟨246, false, (30849/125000)⟩, ⟨179, true, (126249/1000000)⟩, ⟨568, true, (112129/1000000)⟩, ⟨346, true, (7497/62500)⟩, ⟨389, true, (67881/500000)⟩, ⟨358, true, (25679/250000)⟩, ⟨478, true, (63643/200000)⟩, ⟨136, true, (65739/200000)⟩, ⟨359, true, (164399/500000)⟩, ⟨247, true, (15603/50000)⟩, ⟨235, true, (334723/1000000)⟩, ⟨69, true, (2609/8000)⟩, ⟨56, true, (328467/1000000)⟩, ⟨45, true, (179699/500000)⟩, ⟨24, true, (8079/20000)⟩, ⟨135, true, (742317/1000000)⟩, ⟨35, true, (148509/200000)⟩, ⟨579, true, (151907/1000000)⟩, ⟨137, false, (40873/200000)⟩, ⟨247, false, (534667/1000000)⟩, ⟨468, true, (26443/200000)⟩, ⟨457, false, (261879/1000000)⟩, ⟨569, true, (71399/500000)⟩, ⟨567, true, (142467/1000000)⟩, ⟨357, true, (24417/62500)⟩, ⟨345, false, (262819/1000000)⟩, ⟨245, false, (292539/500000)⟩, ⟨25, true, (13423/31250)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 45, 55, 57, 58, 59, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [26, 57, 77, 33, 78, 15, 34], ⟨68, true, (53601/250000)⟩⟩, ⟨.polynomial 77, [82, 36, 24, 25, 41, 65, 53], ⟨269, true, (18527/100000)⟩⟩, ⟨.polynomial 29, [83, 32, 25, 7, 31, 72, 56], ⟨379, true, (181643/1000000)⟩⟩, ⟨.polynomial 78, [30, 33, 76, 8, 29, 73, 57], ⟨479, true, (188289/1000000)⟩⟩, ⟨.polynomial 30, [15, 81, 8], ⟨25, true, (445379/1000000)⟩⟩, ⟨.polynomial 79, [57, 31, 43], ⟨34, false, (194979/250000)⟩⟩, ⟨.polynomial 31, [58, 31, 72], ⟨36, false, (113757/250000)⟩⟩, ⟨.polynomial 32, [17, 84, 44], ⟨35, true, (149709/200000)⟩⟩]
def state33 : List Endpoint := [⟨35, true, (149709/200000)⟩, ⟨36, false, (113757/250000)⟩, ⟨34, false, (194979/250000)⟩, ⟨25, true, (445379/1000000)⟩, ⟨479, true, (188289/1000000)⟩, ⟨379, true, (181643/1000000)⟩, ⟨269, true, (18527/100000)⟩, ⟨68, true, (53601/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [60, 18, 85], ⟨357, false, (259311/500000)⟩⟩, ⟨.polynomial 90, [19, 16, 40], ⟨13, true, (209761/1000000)⟩⟩, ⟨.polynomial 69, [20, 15, 7], ⟨39, true, (14311/25000)⟩⟩, ⟨.polynomial 33, [89, 88, 20], ⟨45, true, (18129/50000)⟩⟩, ⟨.polynomial 91, [20, 19, 12], ⟨15, true, (208533/1000000)⟩⟩, ⟨.polynomial 70, [20, 88, 71], ⟨16, true, (335253/1000000)⟩⟩, ⟨.polynomial 82, [15, 84, 28], ⟨129, true, (346921/1000000)⟩⟩, ⟨.polynomial 83, [58, 81, 35], ⟨156, false, (1137/2500)⟩⟩]
def state34 : List Endpoint := [⟨156, false, (1137/2500)⟩, ⟨129, true, (346921/1000000)⟩, ⟨16, true, (335253/1000000)⟩, ⟨15, true, (208533/1000000)⟩, ⟨45, true, (18129/50000)⟩, ⟨39, true, (14311/25000)⟩, ⟨13, true, (209761/1000000)⟩, ⟨357, false, (259311/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [81, 13, 30], ⟨139, true, (100223/250000)⟩⟩, ⟨.polynomial 72, [53, 32, 74], ⟨578, true, (86899/250000)⟩⟩, ⟨.polynomial 85, [41, 57], ⟨234, true, (71643/500000)⟩⟩, ⟨.polynomial 86, [53, 51], ⟨245, false, (274303/500000)⟩⟩, ⟨.polynomial 44, [48], ⟨345, false, (257683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [75, 25, 98, 32, 97, 6, 80], ⟨179, true, (15903/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [75, 92, 27, 33, 14, 45, 43], ⟨357, true, (79583/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [76, 93, 28, 34, 48, 94, 58], ⟨567, true, (18241/125000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (18241/125000)⟩, ⟨357, true, (79583/200000)⟩, ⟨179, true, (15903/125000)⟩, ⟨345, false, (257683/1000000)⟩, ⟨245, false, (274303/500000)⟩, ⟨234, true, (71643/500000)⟩, ⟨578, true, (86899/250000)⟩, ⟨139, true, (100223/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [76, 90, 49, 36, 14, 67], ⟨136, false, (432771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [77, 91, 50, 37, 12, 53], ⟨156, true, (30031/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 92, 51, 38, 102, 9, 85], ⟨169, true, (104191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [79, 4, 104, 37, 79], ⟨37, false, (19279/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [80, 5, 105, 38, 22, 7], ⟨347, false, (539347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [81, 6, 106, 39, 17, 98], ⟨457, true, (17771/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 45, 29, 55, 111, 53, 104], ⟨236, true, (152129/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [81, 13, 37, 108, 112, 54, 105], ⟨237, true, (39499/250000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (39499/250000)⟩, ⟨236, true, (152129/1000000)⟩, ⟨457, true, (17771/100000)⟩, ⟨347, false, (539347/1000000)⟩, ⟨37, false, (19279/50000)⟩, ⟨169, true, (104191/500000)⟩, ⟨156, true, (30031/100000)⟩, ⟨136, false, (432771/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [12, 95, 103, 104, 102, 28, 62], ⟨679, true, (119139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 35, 31, 105, 107, 100, 50], ⟨368, true, (97537/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [79, 12, 104, 35, 3, 54, 98], ⟨367, true, (18019/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [6, 95, 0, 51, 56, 96, 65], ⟨569, true, (146759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [80, 38, 100, 52, 4, 58, 106], ⟨267, true, (25463/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [80, 11, 57, 103, 118, 32, 117], ⟨26, true, (112573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [81, 12, 58, 104, 17, 79], ⟨456, false, (43673/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [82, 39, 104, 16, 18, 80], ⟨457, false, (129969/500000)⟩⟩]
def state37 : List Endpoint := [⟨457, false, (129969/500000)⟩, ⟨456, false, (43673/250000)⟩, ⟨26, true, (112573/500000)⟩, ⟨267, true, (25463/200000)⟩, ⟨569, true, (146759/1000000)⟩, ⟨367, true, (18019/125000)⟩, ⟨368, true, (97537/1000000)⟩, ⟨679, true, (119139/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨457, false, (129969/500000)⟩, ⟨456, false, (43673/250000)⟩, ⟨26, true, (112573/500000)⟩, ⟨267, true, (25463/200000)⟩, ⟨569, true, (146759/1000000)⟩, ⟨367, true, (18019/125000)⟩, ⟨368, true, (97537/1000000)⟩, ⟨679, true, (119139/1000000)⟩, ⟨237, true, (39499/250000)⟩, ⟨236, true, (152129/1000000)⟩, ⟨457, true, (17771/100000)⟩, ⟨37, false, (19279/50000)⟩, ⟨169, true, (104191/500000)⟩, ⟨136, false, (432771/1000000)⟩, ⟨567, true, (18241/125000)⟩, ⟨357, true, (79583/200000)⟩, ⟨345, false, (257683/1000000)⟩, ⟨245, false, (274303/500000)⟩, ⟨234, true, (71643/500000)⟩, ⟨139, true, (100223/250000)⟩, ⟨156, false, (1137/2500)⟩, ⟨16, true, (335253/1000000)⟩, ⟨15, true, (208533/1000000)⟩, ⟨39, true, (14311/25000)⟩, ⟨357, false, (259311/500000)⟩, ⟨36, false, (113757/250000)⟩, ⟨34, false, (194979/250000)⟩, ⟨25, true, (445379/1000000)⟩, ⟨379, true, (181643/1000000)⟩, ⟨68, true, (53601/250000)⟩, ⟨157, true, (246617/1000000)⟩, ⟨146, true, (23123/125000)⟩, ⟨257, true, (45091/250000)⟩, ⟨79, true, (31481/250000)⟩, ⟨37, true, (264873/1000000)⟩, ⟨246, false, (30849/125000)⟩, ⟨568, true, (112129/1000000)⟩, ⟨346, true, (7497/62500)⟩, ⟨358, true, (25679/250000)⟩, ⟨478, true, (63643/200000)⟩, ⟨359, true, (164399/500000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (63/125)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40, 43, 44, 45, 50, 53, 55, 56, 58, 59, 61, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [24, 14, 5, 66, 67, 62, 39], ⟨468, true, (26677/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [14, 59, 6, 66, 19, 48, 36], ⟨247, false, (52203/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 60, 7, 67, 70, 33], ⟨147, true, (23611/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 61, 8, 68, 43, 62, 7], ⟨579, true, (19403/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [17, 62, 9, 69, 23, 16], ⟨179, true, (130929/1000000)⟩⟩, ⟨.polynomial 1, [19, 63], ⟨135, true, (372889/500000)⟩⟩, ⟨.polynomial 2, [8, 85, 78], ⟨24, true, (205573/500000)⟩⟩, ⟨.polynomial 92, [41, 84, 22], ⟨35, true, (188947/250000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (188947/250000)⟩, ⟨24, true, (205573/500000)⟩, ⟨135, true, (372889/500000)⟩, ⟨179, true, (130929/1000000)⟩, ⟨579, true, (19403/125000)⟩, ⟨147, true, (23611/125000)⟩, ⟨247, false, (52203/100000)⟩, ⟨468, true, (26677/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [86, 85, 18], ⟨45, true, (36371/100000)⟩⟩, ⟨.polynomial 48, [86, 84, 23], ⟨56, true, (41491/125000)⟩⟩, ⟨.polynomial 49, [85, 43, 17], ⟨69, true, (338063/1000000)⟩⟩, ⟨.polynomial 50, [20, 82, 77], ⟨235, true, (338129/1000000)⟩⟩, ⟨.polynomial 51, [84, 15, 72], ⟨247, true, (62663/200000)⟩⟩, ⟨.polynomial 52, [50, 18, 73], ⟨347, true, (22319/62500)⟩⟩, ⟨.polynomial 53, [80, 78, 18], ⟨359, true, (332759/1000000)⟩⟩, ⟨.polynomial 54, [80, 20, 73], ⟨136, true, (41269/125000)⟩⟩]
def state39 : List Endpoint := [⟨136, true, (41269/125000)⟩, ⟨359, true, (332759/1000000)⟩, ⟨347, true, (22319/62500)⟩, ⟨247, true, (62663/200000)⟩, ⟨235, true, (338129/1000000)⟩, ⟨69, true, (338063/1000000)⟩, ⟨56, true, (41491/125000)⟩, ⟨45, true, (36371/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [81, 44, 11], ⟨139, true, (101393/250000)⟩⟩, ⟨.polynomial 56, [77, 16, 74], ⟨478, true, (63877/200000)⟩⟩, ⟨.polynomial 57, [32, 54, 75], ⟨578, true, (351057/1000000)⟩⟩, ⟨.polynomial 7, [99, 57, 11, 93, 68], ⟨38, true, (6627/62500)⟩⟩, ⟨.polynomial 87, [12, 87, 0, 89, 46], ⟨358, true, (106913/1000000)⟩⟩, ⟨.polynomial 74, [1, 85, 44, 27, 46], ⟨389, true, (231/1600)⟩⟩, ⟨.polynomial 10, [91, 6, 90, 88, 65], ⟨346, true, (120157/1000000)⟩⟩, ⟨.polynomial 93, [15, 85, 14, 2, 73], ⟨345, true, (124557/1000000)⟩⟩]
def state40 : List Endpoint := [⟨345, true, (124557/1000000)⟩, ⟨346, true, (120157/1000000)⟩, ⟨389, true, (231/1600)⟩, ⟨358, true, (106913/1000000)⟩, ⟨38, true, (6627/62500)⟩, ⟨578, true, (351057/1000000)⟩, ⟨478, true, (63877/200000)⟩, ⟨139, true, (101393/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [15, 83, 46, 85, 65], ⟨59, true, (43479/250000)⟩⟩, ⟨.polynomial 88, [90, 37, 8, 83, 38], ⟨179, true, (26387/200000)⟩⟩, ⟨.polynomial 59, [68, 27, 105, 97, 16], ⟨246, false, (59799/250000)⟩⟩, ⟨.polynomial 89, [17, 11, 48, 93, 47], ⟨36, true, (30951/100000)⟩⟩, ⟨.polynomial 89, [18, 12, 49, 94, 53], ⟨156, true, (61871/200000)⟩⟩, ⟨.polynomial 94, [19, 35, 58, 95, 54], ⟨568, true, (11497/100000)⟩⟩, ⟨.polynomial 60, [108, 62, 107, 17, 30], ⟨27, true, (176627/1000000)⟩⟩, ⟨.polynomial 61, [109, 46, 108, 17, 31], ⟨37, true, (16883/62500)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (16883/62500)⟩, ⟨27, true, (176627/1000000)⟩, ⟨568, true, (11497/100000)⟩, ⟨156, true, (61871/200000)⟩, ⟨36, true, (30951/100000)⟩, ⟨246, false, (59799/250000)⟩, ⟨179, true, (26387/200000)⟩, ⟨59, true, (43479/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨37, true, (16883/62500)⟩, ⟨27, true, (176627/1000000)⟩, ⟨568, true, (11497/100000)⟩, ⟨156, true, (61871/200000)⟩, ⟨36, true, (30951/100000)⟩, ⟨246, false, (59799/250000)⟩, ⟨179, true, (26387/200000)⟩, ⟨59, true, (43479/250000)⟩, ⟨345, true, (124557/1000000)⟩, ⟨346, true, (120157/1000000)⟩, ⟨389, true, (231/1600)⟩, ⟨358, true, (106913/1000000)⟩, ⟨578, true, (351057/1000000)⟩, ⟨478, true, (63877/200000)⟩, ⟨139, true, (101393/250000)⟩, ⟨136, true, (41269/125000)⟩, ⟨359, true, (332759/1000000)⟩, ⟨347, true, (22319/62500)⟩, ⟨247, true, (62663/200000)⟩, ⟨235, true, (338129/1000000)⟩, ⟨69, true, (338063/1000000)⟩, ⟨56, true, (41491/125000)⟩, ⟨45, true, (36371/100000)⟩, ⟨35, true, (188947/250000)⟩, ⟨24, true, (205573/500000)⟩, ⟨135, true, (372889/500000)⟩, ⟨579, true, (19403/125000)⟩, ⟨147, true, (23611/125000)⟩, ⟨247, false, (52203/100000)⟩, ⟨468, true, (26677/200000)⟩, ⟨457, false, (129969/500000)⟩, ⟨569, true, (146759/1000000)⟩, ⟨237, true, (39499/250000)⟩, ⟨37, false, (19279/50000)⟩, ⟨567, true, (18241/125000)⟩, ⟨357, true, (79583/200000)⟩, ⟨345, false, (257683/1000000)⟩, ⟨245, false, (274303/500000)⟩, ⟨357, false, (259311/500000)⟩, ⟨36, false, (113757/250000)⟩, ⟨25, true, (445379/1000000)⟩, ⟨379, true, (181643/1000000)⟩, ⟨157, true, (246617/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 36, 40, 43, 46, 47, 48, 49, 56, 57, 59, 60, 62, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 61, [78, 35, 77, 17, 33], ⟨457, true, (91053/500000)⟩⟩, ⟨.polynomial 61, [34, 31, 79, 36, 18], ⟨57, false, (88519/500000)⟩⟩, ⟨.polynomial 62, [80, 44, 79, 29, 32], ⟨17, true, (155813/1000000)⟩⟩, ⟨.polynomial 63, [81, 15, 80, 16, 33], ⟨78, true, (239869/1000000)⟩⟩, ⟨.polynomial 64, [64, 4, 18, 81, 20, 1, 48], ⟨79, true, (4089/31250)⟩⟩, ⟨.polynomial 65, [28, 75, 21, 6, 12, 37, 57], ⟨257, true, (93253/500000)⟩⟩, ⟨.polynomial 66, [65, 14, 67, 31, 33, 73, 44], ⟨146, true, (189941/1000000)⟩⟩, ⟨.polynomial 95, [33, 16, 48, 71, 23, 68, 45], ⟨469, true, (64103/500000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (64103/500000)⟩, ⟨146, true, (189941/1000000)⟩, ⟨257, true, (93253/500000)⟩, ⟨79, true, (4089/31250)⟩, ⟨78, true, (239869/1000000)⟩, ⟨17, true, (155813/1000000)⟩, ⟨57, false, (88519/500000)⟩, ⟨457, true, (91053/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [88, 50, 27, 5, 48, 74, 61], ⟨127, true, (33383/250000)⟩⟩, ⟨.polynomial 26, [32, 68, 76, 6, 30, 75, 48], ⟨157, true, (63539/250000)⟩⟩, ⟨.polynomial 68, [32, 68, 87, 39, 88, 12, 40], ⟨68, true, (218983/1000000)⟩⟩, ⟨.polynomial 77, [91, 42, 30, 31, 51, 76, 64], ⟨269, true, (48311/250000)⟩⟩, ⟨.polynomial 29, [92, 38, 31, 7, 35, 82, 67], ⟨379, true, (186909/1000000)⟩⟩, ⟨.polynomial 78, [37, 39, 86, 8, 35, 83, 68], ⟨479, true, (97211/500000)⟩⟩, ⟨.polynomial 30, [15, 91, 8], ⟨25, true, (456133/1000000)⟩⟩, ⟨.polynomial 79, [68, 37, 51], ⟨34, false, (192617/250000)⟩⟩]
def state43 : List Endpoint := [⟨34, false, (192617/250000)⟩, ⟨25, true, (456133/1000000)⟩, ⟨479, true, (97211/500000)⟩, ⟨379, true, (186909/1000000)⟩, ⟨269, true, (48311/250000)⟩, ⟨68, true, (218983/1000000)⟩, ⟨157, true, (63539/250000)⟩, ⟨127, true, (33383/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [69, 37, 83], ⟨36, false, (451567/1000000)⟩⟩, ⟨.polynomial 32, [17, 94, 52], ⟨35, true, (761043/1000000)⟩⟩, ⟨.polynomial 32, [71, 18, 95], ⟨357, false, (513367/1000000)⟩⟩, ⟨.polynomial 69, [19, 14, 6], ⟨39, true, (117577/200000)⟩⟩, ⟨.polynomial 33, [98, 97, 19], ⟨45, true, (184053/500000)⟩⟩, ⟨.polynomial 91, [19, 18, 11], ⟨15, true, (232931/1000000)⟩⟩, ⟨.polynomial 70, [19, 97, 81], ⟨16, true, (341813/1000000)⟩⟩, ⟨.polynomial 40, [89, 10, 29], ⟨139, true, (102961/250000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (102961/250000)⟩, ⟨16, true, (341813/1000000)⟩, ⟨15, true, (232931/1000000)⟩, ⟨45, true, (184053/500000)⟩, ⟨39, true, (117577/200000)⟩, ⟨357, false, (513367/1000000)⟩, ⟨35, true, (761043/1000000)⟩, ⟨36, false, (451567/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [58, 26, 82], ⟨578, true, (176949/500000)⟩⟩, ⟨.polynomial 85, [44, 62], ⟨234, true, (156799/1000000)⟩⟩, ⟨.polynomial 86, [56, 54], ⟨245, false, (132701/250000)⟩⟩, ⟨.polynomial 42, [5], ⟨13, true, (232931/1000000)⟩⟩, ⟨.polynomial 44, [36], ⟨135, false, (875443/1000000)⟩⟩, ⟨.polynomial 44, [54], ⟨345, false, (127111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [84, 100, 25, 31, 12, 49, 46], ⟨357, true, (20159/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [85, 101, 26, 32, 52, 102, 62], ⟨567, true, (148101/1000000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (148101/1000000)⟩, ⟨357, true, (20159/50000)⟩, ⟨345, false, (127111/500000)⟩, ⟨135, false, (875443/1000000)⟩, ⟨13, true, (232931/1000000)⟩, ⟨245, false, (132701/250000)⟩, ⟨234, true, (156799/1000000)⟩, ⟨578, true, (176949/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨567, true, (148101/1000000)⟩, ⟨357, true, (20159/50000)⟩, ⟨345, false, (127111/500000)⟩, ⟨135, false, (875443/1000000)⟩, ⟨13, true, (232931/1000000)⟩, ⟨245, false, (132701/250000)⟩, ⟨234, true, (156799/1000000)⟩, ⟨578, true, (176949/500000)⟩, ⟨139, true, (102961/250000)⟩, ⟨16, true, (341813/1000000)⟩, ⟨15, true, (232931/1000000)⟩, ⟨45, true, (184053/500000)⟩, ⟨39, true, (117577/200000)⟩, ⟨357, false, (513367/1000000)⟩, ⟨36, false, (451567/1000000)⟩, ⟨34, false, (192617/250000)⟩, ⟨25, true, (456133/1000000)⟩, ⟨479, true, (97211/500000)⟩, ⟨379, true, (186909/1000000)⟩, ⟨269, true, (48311/250000)⟩, ⟨68, true, (218983/1000000)⟩, ⟨157, true, (63539/250000)⟩, ⟨127, true, (33383/250000)⟩, ⟨469, true, (64103/500000)⟩, ⟨146, true, (189941/1000000)⟩, ⟨257, true, (93253/500000)⟩, ⟨79, true, (4089/31250)⟩, ⟨78, true, (239869/1000000)⟩, ⟨37, true, (16883/62500)⟩, ⟨568, true, (11497/100000)⟩, ⟨156, true, (61871/200000)⟩, ⟨36, true, (30951/100000)⟩, ⟨246, false, (59799/250000)⟩, ⟨179, true, (26387/200000)⟩, ⟨345, true, (124557/1000000)⟩, ⟨346, true, (120157/1000000)⟩, ⟨389, true, (231/1600)⟩, ⟨358, true, (106913/1000000)⟩, ⟨478, true, (63877/200000)⟩, ⟨136, true, (41269/125000)⟩, ⟨359, true, (332759/1000000)⟩, ⟨247, true, (62663/200000)⟩, ⟨235, true, (338129/1000000)⟩, ⟨56, true, (41491/125000)⟩, ⟨579, true, (19403/125000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 48, 50, 51, 53, 58, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [54, 68, 43, 31, 4, 3], ⟨136, false, (42631/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 69, 44, 32, 77, 9, 62], ⟨169, true, (106873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [56, 3, 79, 30, 56], ⟨37, false, (76063/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [57, 4, 80, 31, 18, 5], ⟨347, false, (33101/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [58, 5, 81, 32, 15, 38], ⟨457, true, (182541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 34, 25, 48, 85, 47, 79], ⟨236, true, (77121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 13, 33, 83, 86, 48, 80], ⟨237, true, (40021/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [12, 72, 79, 80, 78, 24, 51], ⟨679, true, (121671/1000000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (121671/1000000)⟩, ⟨237, true, (40021/250000)⟩, ⟨236, true, (77121/500000)⟩, ⟨457, true, (182541/1000000)⟩, ⟨347, false, (33101/62500)⟩, ⟨37, false, (76063/200000)⟩, ⟨169, true, (106873/500000)⟩, ⟨136, false, (42631/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 31, 27, 81, 82, 77, 44], ⟨368, true, (98451/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [56, 42, 80, 31, 3, 48, 75], ⟨367, true, (29071/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [6, 72, 0, 45, 50, 73, 54], ⟨569, true, (74609/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [57, 34, 77, 46, 4, 52, 82], ⟨267, true, (128113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [15, 42, 51, 80, 46, 82], ⟨346, true, (60349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 43, 52, 81, 15, 58], ⟨456, false, (172303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 44, 53, 82, 17], ⟨156, false, (452291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [18, 36, 82, 16, 17, 60], ⟨457, false, (258461/1000000)⟩⟩]
def state47 : List Endpoint := [⟨457, false, (258461/1000000)⟩, ⟨156, false, (452291/1000000)⟩, ⟨456, false, (172303/1000000)⟩, ⟨346, true, (60349/500000)⟩, ⟨267, true, (128113/1000000)⟩, ⟨569, true, (74609/500000)⟩, ⟨367, true, (29071/200000)⟩, ⟨368, true, (98451/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [29, 16, 6, 84, 85, 80, 54], ⟨468, true, (134011/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [16, 77, 7, 84, 23, 66, 49], ⟨247, false, (512053/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 78, 8, 85, 88, 42], ⟨147, true, (3013/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 79, 9, 86, 59, 80, 8], ⟨579, true, (157567/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [19, 80, 10, 87, 28, 18], ⟨179, true, (136473/1000000)⟩⟩, ⟨.polynomial 92, [49, 98, 22], ⟨35, true, (191577/250000)⟩⟩, ⟨.polynomial 46, [100, 99, 17], ⟨45, true, (368541/1000000)⟩⟩, ⟨.polynomial 96, [102, 43, 6], ⟨48, true, (222997/500000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (222997/500000)⟩, ⟨45, true, (368541/1000000)⟩, ⟨35, true, (191577/250000)⟩, ⟨179, true, (136473/1000000)⟩, ⟨579, true, (157567/1000000)⟩, ⟨147, true, (3013/15625)⟩, ⟨247, false, (512053/1000000)⟩, ⟨468, true, (134011/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [101, 99, 24], ⟨56, true, (334101/1000000)⟩⟩, ⟨.polynomial 49, [100, 51, 17], ⟨69, true, (345519/1000000)⟩⟩, ⟨.polynomial 50, [20, 98, 94], ⟨235, true, (170121/500000)⟩⟩, ⟨.polynomial 51, [100, 15, 89], ⟨247, true, (314113/1000000)⟩⟩, ⟨.polynomial 52, [15, 18, 90], ⟨347, true, (359053/1000000)⟩⟩, ⟨.polynomial 97, [30, 96, 50], ⟨135, true, (11724/15625)⟩⟩, ⟨.polynomial 53, [98, 96, 19], ⟨359, true, (167609/500000)⟩⟩, ⟨.polynomial 54, [98, 21, 91], ⟨136, true, (66271/200000)⟩⟩]
def state49 : List Endpoint := [⟨136, true, (66271/200000)⟩, ⟨359, true, (167609/500000)⟩, ⟨135, true, (11724/15625)⟩, ⟨347, true, (359053/1000000)⟩, ⟨247, true, (314113/1000000)⟩, ⟨235, true, (170121/500000)⟩, ⟨69, true, (345519/1000000)⟩, ⟨56, true, (334101/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨136, true, (66271/200000)⟩, ⟨359, true, (167609/500000)⟩, ⟨135, true, (11724/15625)⟩, ⟨347, true, (359053/1000000)⟩, ⟨247, true, (314113/1000000)⟩, ⟨235, true, (170121/500000)⟩, ⟨69, true, (345519/1000000)⟩, ⟨56, true, (334101/1000000)⟩, ⟨48, true, (222997/500000)⟩, ⟨45, true, (368541/1000000)⟩, ⟨35, true, (191577/250000)⟩, ⟨179, true, (136473/1000000)⟩, ⟨579, true, (157567/1000000)⟩, ⟨147, true, (3013/15625)⟩, ⟨247, false, (512053/1000000)⟩, ⟨468, true, (134011/1000000)⟩, ⟨457, false, (258461/1000000)⟩, ⟨156, false, (452291/1000000)⟩, ⟨456, false, (172303/1000000)⟩, ⟨569, true, (74609/500000)⟩, ⟨368, true, (98451/1000000)⟩, ⟨237, true, (40021/250000)⟩, ⟨37, false, (76063/200000)⟩, ⟨169, true, (106873/500000)⟩, ⟨136, false, (42631/100000)⟩, ⟨567, true, (148101/1000000)⟩, ⟨357, true, (20159/50000)⟩, ⟨345, false, (127111/500000)⟩, ⟨135, false, (875443/1000000)⟩, ⟨16, true, (341813/1000000)⟩, ⟨15, true, (232931/1000000)⟩, ⟨39, true, (117577/200000)⟩, ⟨357, false, (513367/1000000)⟩, ⟨36, false, (451567/1000000)⟩, ⟨34, false, (192617/250000)⟩, ⟨25, true, (456133/1000000)⟩, ⟨379, true, (186909/1000000)⟩, ⟨68, true, (218983/1000000)⟩, ⟨157, true, (63539/250000)⟩, ⟨257, true, (93253/500000)⟩, ⟨568, true, (11497/100000)⟩, ⟨345, true, (124557/1000000)⟩, ⟨358, true, (106913/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 41, 42, 44, 45, 46, 47, 48, 50, 52, 53, 57, 61, 66, 69, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 55, [64, 36, 11], ⟨139, true, (208191/500000)⟩⟩, ⟨.polynomial 56, [60, 16, 57], ⟨478, true, (320011/1000000)⟩⟩, ⟨.polynomial 57, [27, 42, 58], ⟨578, true, (356071/1000000)⟩⟩, ⟨.polynomial 7, [80, 45, 13, 74, 51], ⟨38, true, (107849/1000000)⟩⟩, ⟨.polynomial 87, [14, 70, 0, 45, 38], ⟨358, true, (109933/1000000)⟩⟩, ⟨.polynomial 74, [1, 68, 36, 25, 38], ⟨389, true, (75191/500000)⟩⟩, ⟨.polynomial 93, [16, 67, 15, 1, 55], ⟨345, true, (31883/250000)⟩⟩, ⟨.polynomial 58, [16, 65, 37, 67, 50], ⟨59, true, (457/2500)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (457/2500)⟩, ⟨345, true, (31883/250000)⟩, ⟨389, true, (75191/500000)⟩, ⟨358, true, (109933/1000000)⟩, ⟨38, true, (107849/1000000)⟩, ⟨578, true, (356071/1000000)⟩, ⟨478, true, (320011/1000000)⟩, ⟨139, true, (208191/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 88, [72, 31, 7, 65, 32], ⟨179, true, (137463/1000000)⟩⟩, ⟨.polynomial 89, [16, 9, 38, 74, 26], ⟨36, true, (6301/20000)⟩⟩, ⟨.polynomial 89, [17, 10, 39, 75, 43], ⟨156, true, (63111/200000)⟩⟩, ⟨.polynomial 94, [18, 31, 48, 76, 44], ⟨568, true, (5897/50000)⟩⟩, ⟨.polynomial 98, [82, 37, 81, 71, 30], ⟨267, true, (130133/1000000)⟩⟩, ⟨.polynomial 60, [88, 52, 87, 17, 29], ⟨27, true, (180133/1000000)⟩⟩, ⟨.polynomial 61, [89, 40, 88, 17, 30], ⟨37, true, (68567/250000)⟩⟩, ⟨.polynomial 61, [90, 41, 89, 18, 37], ⟨457, true, (186391/1000000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (186391/1000000)⟩, ⟨37, true, (68567/250000)⟩, ⟨27, true, (180133/1000000)⟩, ⟨267, true, (130133/1000000)⟩, ⟨568, true, (5897/50000)⟩, ⟨156, true, (63111/200000)⟩, ⟨36, true, (6301/20000)⟩, ⟨179, true, (137463/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [38, 32, 91, 42, 19], ⟨57, false, (169337/1000000)⟩⟩, ⟨.polynomial 62, [92, 55, 91, 30, 33], ⟨17, true, (40209/250000)⟩⟩, ⟨.polynomial 63, [93, 15, 92, 16, 34], ⟨78, true, (243269/1000000)⟩⟩, ⟨.polynomial 64, [77, 4, 18, 93, 20, 1, 47], ⟨79, true, (26991/200000)⟩⟩, ⟨.polynomial 65, [30, 88, 21, 6, 12, 41, 70], ⟨257, true, (191717/1000000)⟩⟩, ⟨.polynomial 66, [78, 14, 80, 23, 34, 86, 53], ⟨146, true, (48491/250000)⟩⟩, ⟨.polynomial 99, [31, 42, 83, 12, 30, 87, 71], ⟨346, true, (61073/500000)⟩⟩, ⟨.polynomial 95, [35, 0, 59, 85, 24, 82, 55], ⟨469, true, (132077/1000000)⟩⟩]
def state52 : List Endpoint := [⟨469, true, (132077/1000000)⟩, ⟨346, true, (61073/500000)⟩, ⟨146, true, (48491/250000)⟩, ⟨257, true, (191717/1000000)⟩, ⟨79, true, (26991/200000)⟩, ⟨78, true, (243269/1000000)⟩, ⟨17, true, (40209/250000)⟩, ⟨57, false, (169337/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 100, [82, 27, 23, 8, 25, 37, 52], ⟨479, true, (25079/125000)⟩⟩, ⟨.polynomial 67, [102, 63, 30, 7, 60, 89, 76], ⟨127, true, (137799/1000000)⟩⟩, ⟨.polynomial 26, [36, 83, 91, 8, 33, 90, 59], ⟨157, true, (32469/125000)⟩⟩, ⟨.polynomial 68, [36, 83, 101, 42, 102, 15, 43], ⟨68, true, (111633/500000)⟩⟩, ⟨.polynomial 77, [105, 47, 33, 34, 63, 91, 79], ⟨269, true, (39671/200000)⟩⟩, ⟨.polynomial 29, [106, 41, 34, 9, 39, 97, 82], ⟨379, true, (191069/1000000)⟩⟩, ⟨.polynomial 30, [16, 104, 9], ⟨25, true, (9297/20000)⟩⟩, ⟨.polynomial 79, [82, 40, 58], ⟨34, false, (11909/15625)⟩⟩]
def state53 : List Endpoint := [⟨34, false, (11909/15625)⟩, ⟨25, true, (9297/20000)⟩, ⟨379, true, (191069/1000000)⟩, ⟨269, true, (39671/200000)⟩, ⟨68, true, (111633/500000)⟩, ⟨157, true, (32469/125000)⟩, ⟨127, true, (137799/1000000)⟩, ⟨479, true, (25079/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨34, false, (11909/15625)⟩, ⟨25, true, (9297/20000)⟩, ⟨379, true, (191069/1000000)⟩, ⟨269, true, (39671/200000)⟩, ⟨68, true, (111633/500000)⟩, ⟨157, true, (32469/125000)⟩, ⟨127, true, (137799/1000000)⟩, ⟨479, true, (25079/125000)⟩, ⟨469, true, (132077/1000000)⟩, ⟨346, true, (61073/500000)⟩, ⟨146, true, (48491/250000)⟩, ⟨257, true, (191717/1000000)⟩, ⟨79, true, (26991/200000)⟩, ⟨78, true, (243269/1000000)⟩, ⟨17, true, (40209/250000)⟩, ⟨57, false, (169337/1000000)⟩, ⟨457, true, (186391/1000000)⟩, ⟨37, true, (68567/250000)⟩, ⟨27, true, (180133/1000000)⟩, ⟨267, true, (130133/1000000)⟩, ⟨568, true, (5897/50000)⟩, ⟨156, true, (63111/200000)⟩, ⟨36, true, (6301/20000)⟩, ⟨179, true, (137463/1000000)⟩, ⟨345, true, (31883/250000)⟩, ⟨389, true, (75191/500000)⟩, ⟨358, true, (109933/1000000)⟩, ⟨478, true, (320011/1000000)⟩, ⟨136, true, (66271/200000)⟩, ⟨359, true, (167609/500000)⟩, ⟨235, true, (170121/500000)⟩, ⟨56, true, (334101/1000000)⟩, ⟨579, true, (157567/1000000)⟩, ⟨247, false, (512053/1000000)⟩, ⟨457, false, (258461/1000000)⟩, ⟨569, true, (74609/500000)⟩, ⟨567, true, (148101/1000000)⟩, ⟨357, true, (20159/50000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 32, 33, 37, 39, 44, 46, 48, 51, 57, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [46, 31, 60], ⟨36, false, (224697/500000)⟩⟩, ⟨.polynomial 32, [18, 70, 38], ⟨35, true, (48153/62500)⟩⟩, ⟨.polynomial 32, [48, 19, 71], ⟨357, false, (509227/1000000)⟩⟩, ⟨.polynomial 69, [20, 15, 5], ⟨39, true, (150073/250000)⟩⟩, ⟨.polynomial 33, [74, 73, 20], ⟨45, true, (372391/1000000)⟩⟩, ⟨.polynomial 91, [20, 19, 10], ⟨15, true, (251251/1000000)⟩⟩, ⟨.polynomial 101, [71, 25, 60], ⟨247, true, (316133/1000000)⟩⟩, ⟨.polynomial 102, [44, 66, 12], ⟨135, true, (188983/250000)⟩⟩]
def state54 : List Endpoint := [⟨135, true, (188983/250000)⟩, ⟨247, true, (316133/1000000)⟩, ⟨15, true, (251251/1000000)⟩, ⟨45, true, (372391/1000000)⟩, ⟨39, true, (150073/250000)⟩, ⟨357, false, (509227/1000000)⟩, ⟨35, true, (48153/62500)⟩, ⟨36, false, (224697/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [67, 10, 31], ⟨139, true, (105383/250000)⟩⟩, ⟨.polynomial 72, [45, 29, 60], ⟨578, true, (359041/1000000)⟩⟩, ⟨.polynomial 86, [44, 43], ⟨245, false, (258741/500000)⟩⟩, ⟨.polynomial 42, [5], ⟨13, true, (251251/1000000)⟩⟩, ⟨.polynomial 44, [36], ⟨135, false, (218117/250000)⟩⟩, ⟨.polynomial 44, [5], ⟨345, false, (61017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [61, 77, 26, 32, 12, 44, 43], ⟨357, true, (203359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [62, 78, 27, 33, 46, 79, 50], ⟨567, true, (149549/1000000)⟩⟩]
def state55 : List Endpoint := [⟨567, true, (149549/1000000)⟩, ⟨357, true, (203359/500000)⟩, ⟨345, false, (61017/250000)⟩, ⟨135, false, (218117/250000)⟩, ⟨13, true, (251251/1000000)⟩, ⟨245, false, (258741/500000)⟩, ⟨578, true, (359041/1000000)⟩, ⟨139, true, (105383/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 2,3, true⟩, [62, 76, 47, 38, 66, 59], ⟨236, false, (215333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [63, 77, 48, 39, 5, 4], ⟨136, false, (42067/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,7, false⟩, [64, 78, 49, 40, 35, 15], ⟨367, false, (231989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 79, 50, 41, 87, 10, 72], ⟨169, true, (218229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [66, 5, 89, 37, 70, 68], ⟨27, false, (68241/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 6, 90, 38, 67], ⟨37, false, (376777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [68, 7, 91, 39, 22, 8], ⟨347, false, (259591/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 43, 27, 54, 95, 53, 89], ⟨236, true, (155979/1000000)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (155979/1000000)⟩, ⟨347, false, (259591/500000)⟩, ⟨37, false, (376777/1000000)⟩, ⟨27, false, (68241/200000)⟩, ⟨169, true, (218229/1000000)⟩, ⟨367, false, (231989/1000000)⟩, ⟨136, false, (42067/100000)⟩, ⟨236, false, (215333/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 14, 37, 93, 96, 54, 90], ⟨237, true, (161621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [14, 82, 89, 90, 88, 32, 57], ⟨679, true, (61973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, true⟩, [59, 80, 45, 91, 75, 5], ⟨26, false, (501333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 35, 30, 92, 93, 88, 52], ⟨368, true, (6193/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [67, 51, 91, 34, 4, 56, 86], ⟨367, true, (146553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [6, 83, 0, 38, 58, 84, 61], ⟨569, true, (75789/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [17, 51, 58, 90, 54, 92], ⟨346, true, (122411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 52, 59, 91, 17, 69], ⟨456, false, (33477/200000)⟩⟩]
def state57 : List Endpoint := [⟨456, false, (33477/200000)⟩, ⟨346, true, (122411/1000000)⟩, ⟨569, true, (75789/500000)⟩, ⟨367, true, (146553/1000000)⟩, ⟨368, true, (6193/62500)⟩, ⟨26, false, (501333/1000000)⟩, ⟨679, true, (61973/500000)⟩, ⟨237, true, (161621/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [19, 37, 91, 17, 18, 70], ⟨457, false, (7967/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 17, 4, 93, 94, 89, 60], ⟨468, true, (67229/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,3, true⟩, [16, 86, 5, 93, 76, 17], ⟨237, false, (57923/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 87, 6, 94, 97, 45], ⟨147, true, (196307/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 88, 7, 95, 65, 89, 6], ⟨579, true, (79749/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [19, 89, 8, 96, 28, 17], ⟨179, true, (28287/200000)⟩⟩, ⟨.polynomial 92, [55, 107, 23], ⟨35, true, (386993/500000)⟩⟩, ⟨.polynomial 96, [110, 43, 5], ⟨48, true, (112681/250000)⟩⟩]
def state58 : List Endpoint := [⟨48, true, (112681/250000)⟩, ⟨35, true, (386993/500000)⟩, ⟨179, true, (28287/200000)⟩, ⟨579, true, (79749/500000)⟩, ⟨147, true, (196307/1000000)⟩, ⟨237, false, (57923/125000)⟩, ⟨468, true, (67229/500000)⟩, ⟨457, false, (7967/31250)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨48, true, (112681/250000)⟩, ⟨35, true, (386993/500000)⟩, ⟨179, true, (28287/200000)⟩, ⟨579, true, (79749/500000)⟩, ⟨147, true, (196307/1000000)⟩, ⟨237, false, (57923/125000)⟩, ⟨468, true, (67229/500000)⟩, ⟨457, false, (7967/31250)⟩, ⟨456, false, (33477/200000)⟩, ⟨346, true, (122411/1000000)⟩, ⟨569, true, (75789/500000)⟩, ⟨367, true, (146553/1000000)⟩, ⟨368, true, (6193/62500)⟩, ⟨26, false, (501333/1000000)⟩, ⟨679, true, (61973/500000)⟩, ⟨237, true, (161621/1000000)⟩, ⟨236, true, (155979/1000000)⟩, ⟨37, false, (376777/1000000)⟩, ⟨169, true, (218229/1000000)⟩, ⟨367, false, (231989/1000000)⟩, ⟨136, false, (42067/100000)⟩, ⟨567, true, (149549/1000000)⟩, ⟨357, true, (203359/500000)⟩, ⟨345, false, (61017/250000)⟩, ⟨135, false, (218117/250000)⟩, ⟨13, true, (251251/1000000)⟩, ⟨245, false, (258741/500000)⟩, ⟨247, true, (316133/1000000)⟩, ⟨15, true, (251251/1000000)⟩, ⟨45, true, (372391/1000000)⟩, ⟨39, true, (150073/250000)⟩, ⟨357, false, (509227/1000000)⟩, ⟨36, false, (224697/500000)⟩, ⟨34, false, (11909/15625)⟩, ⟨25, true, (9297/20000)⟩, ⟨379, true, (191069/1000000)⟩, ⟨68, true, (111633/500000)⟩, ⟨157, true, (32469/125000)⟩, ⟨257, true, (191717/1000000)⟩, ⟨79, true, (26991/200000)⟩, ⟨568, true, (5897/50000)⟩, ⟨345, true, (31883/250000)⟩, ⟨358, true, (109933/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 45, 51, 52, 60, 64, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [74, 72, 21], ⟨56, true, (335549/1000000)⟩⟩, ⟨.polynomial 49, [73, 40, 15], ⟨69, true, (351901/1000000)⟩⟩, ⟨.polynomial 50, [18, 71, 67], ⟨235, true, (341979/1000000)⟩⟩, ⟨.polynomial 52, [12, 14, 62], ⟨347, true, (90491/250000)⟩⟩, ⟨.polynomial 97, [26, 68, 41], ⟨135, true, (75947/100000)⟩⟩, ⟨.polynomial 53, [70, 68, 15], ⟨359, true, (168789/500000)⟩⟩, ⟨.polynomial 54, [70, 17, 63], ⟨136, true, (332553/1000000)⟩⟩, ⟨.polynomial 55, [71, 42, 9], ⟨139, true, (13297/31250)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (13297/31250)⟩, ⟨136, true, (332553/1000000)⟩, ⟨359, true, (168789/500000)⟩, ⟨135, true, (75947/100000)⟩, ⟨347, true, (90491/250000)⟩, ⟨235, true, (341979/1000000)⟩, ⟨69, true, (351901/1000000)⟩, ⟨56, true, (335549/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 56, [67, 14, 64], ⟨478, true, (160229/500000)⟩⟩, ⟨.polynomial 57, [30, 49, 65], ⟨578, true, (360489/1000000)⟩⟩, ⟨.polynomial 7, [87, 52, 11, 81, 58], ⟨38, true, (109171/1000000)⟩⟩, ⟨.polynomial 87, [12, 77, 0, 52, 44], ⟨358, true, (28177/250000)⟩⟩, ⟨.polynomial 8, [13, 5, 37, 77, 36], ⟨36, true, (321797/1000000)⟩⟩, ⟨.polynomial 74, [2, 76, 43, 25, 45], ⟨389, true, (19369/125000)⟩⟩, ⟨.polynomial 93, [15, 75, 43, 2, 63], ⟨345, true, (130009/1000000)⟩⟩, ⟨.polynomial 58, [44, 73, 43, 75, 58], ⟨59, true, (94769/500000)⟩⟩]
def state60 : List Endpoint := [⟨59, true, (94769/500000)⟩, ⟨345, true, (130009/1000000)⟩, ⟨389, true, (19369/125000)⟩, ⟨36, true, (321797/1000000)⟩, ⟨358, true, (28177/250000)⟩, ⟨38, true, (109171/1000000)⟩, ⟨578, true, (360489/1000000)⟩, ⟨478, true, (160229/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 88, [80, 34, 8, 73, 36], ⟨179, true, (142313/1000000)⟩⟩, ⟨.polynomial 59, [30, 25, 93, 86, 16], ⟨246, false, (224309/1000000)⟩⟩, ⟨.polynomial 94, [17, 30, 54, 83, 50], ⟨568, true, (120189/1000000)⟩⟩, ⟨.polynomial 98, [89, 40, 88, 78, 27], ⟨267, true, (134761/1000000)⟩⟩, ⟨.polynomial 60, [95, 58, 94, 47, 27], ⟨27, true, (23157/125000)⟩⟩, ⟨.polynomial 61, [96, 43, 95, 17, 28], ⟨37, true, (70101/250000)⟩⟩, ⟨.polynomial 61, [97, 44, 96, 18, 39], ⟨457, true, (94867/500000)⟩⟩, ⟨.polynomial 61, [40, 30, 98, 45, 19], ⟨57, false, (160879/1000000)⟩⟩]
def state61 : List Endpoint := [⟨57, false, (160879/1000000)⟩, ⟨457, true, (94867/500000)⟩, ⟨37, true, (70101/250000)⟩, ⟨27, true, (23157/125000)⟩, ⟨267, true, (134761/1000000)⟩, ⟨568, true, (120189/1000000)⟩, ⟨246, false, (224309/1000000)⟩, ⟨179, true, (142313/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [99, 61, 98, 28, 31], ⟨17, true, (166363/1000000)⟩⟩, ⟨.polynomial 63, [100, 15, 99, 16, 32], ⟨78, true, (248399/1000000)⟩⟩, ⟨.polynomial 64, [84, 4, 18, 100, 20, 1, 50], ⟨79, true, (27923/200000)⟩⟩, ⟨.polynomial 65, [28, 95, 21, 6, 11, 42, 77], ⟨257, true, (196767/1000000)⟩⟩, ⟨.polynomial 66, [85, 13, 87, 23, 32, 93, 59], ⟨146, true, (24787/125000)⟩⟩, ⟨.polynomial 99, [58, 41, 90, 16, 29, 94, 78], ⟨346, true, (62033/500000)⟩⟩, ⟨.polynomial 95, [33, 0, 65, 92, 24, 89, 61], ⟨469, true, (67703/500000)⟩⟩, ⟨.polynomial 67, [108, 68, 28, 6, 65, 95, 82], ⟨127, true, (4431/31250)⟩⟩]
def state62 : List Endpoint := [⟨127, true, (4431/31250)⟩, ⟨469, true, (67703/500000)⟩, ⟨346, true, (62033/500000)⟩, ⟨146, true, (24787/125000)⟩, ⟨257, true, (196767/1000000)⟩, ⟨79, true, (27923/200000)⟩, ⟨78, true, (248399/1000000)⟩, ⟨17, true, (166363/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨127, true, (4431/31250)⟩, ⟨469, true, (67703/500000)⟩, ⟨346, true, (62033/500000)⟩, ⟨146, true, (24787/125000)⟩, ⟨257, true, (196767/1000000)⟩, ⟨79, true, (27923/200000)⟩, ⟨78, true, (248399/1000000)⟩, ⟨17, true, (166363/1000000)⟩, ⟨57, false, (160879/1000000)⟩, ⟨457, true, (94867/500000)⟩, ⟨37, true, (70101/250000)⟩, ⟨27, true, (23157/125000)⟩, ⟨267, true, (134761/1000000)⟩, ⟨568, true, (120189/1000000)⟩, ⟨246, false, (224309/1000000)⟩, ⟨179, true, (142313/1000000)⟩, ⟨345, true, (130009/1000000)⟩, ⟨389, true, (19369/125000)⟩, ⟨36, true, (321797/1000000)⟩, ⟨358, true, (28177/250000)⟩, ⟨478, true, (160229/500000)⟩, ⟨136, true, (332553/1000000)⟩, ⟨359, true, (168789/500000)⟩, ⟨235, true, (341979/1000000)⟩, ⟨69, true, (351901/1000000)⟩, ⟨56, true, (335549/1000000)⟩, ⟨35, true, (386993/500000)⟩, ⟨579, true, (79749/500000)⟩, ⟨237, false, (57923/125000)⟩, ⟨468, true, (67229/500000)⟩, ⟨457, false, (7967/31250)⟩, ⟨569, true, (75789/500000)⟩, ⟨367, false, (231989/1000000)⟩, ⟨567, true, (149549/1000000)⟩, ⟨357, true, (203359/500000)⟩, ⟨345, false, (61017/250000)⟩, ⟨245, false, (258741/500000)⟩, ⟨45, true, (372391/1000000)⟩, ⟨36, false, (224697/500000)⟩, ⟨25, true, (9297/20000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 26, 29, 30, 31, 33, 35, 37, 38, 39, 42, 51, 53, 54, 55, 58, 61, 64, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 26, [26, 54, 62, 7, 25, 61, 38], ⟨157, true, (264041/1000000)⟩⟩, ⟨.polynomial 68, [38, 54, 72, 30, 73, 14, 31], ⟨68, true, (114367/500000)⟩⟩, ⟨.polynomial 77, [76, 33, 25, 26, 41, 62, 50], ⟨269, true, (40541/200000)⟩⟩, ⟨.polynomial 29, [77, 30, 26, 8, 29, 68, 53], ⟨379, true, (195013/1000000)⟩⟩, ⟨.polynomial 30, [15, 75, 8], ⟨25, true, (475023/1000000)⟩⟩, ⟨.polynomial 79, [53, 42, 40], ⟨34, false, (187043/250000)⟩⟩, ⟨.polynomial 31, [54, 31, 68], ⟨36, false, (223973/500000)⟩⟩, ⟨.polynomial 32, [17, 78, 41], ⟨35, true, (390061/500000)⟩⟩]
def state63 : List Endpoint := [⟨35, true, (390061/500000)⟩, ⟨36, false, (223973/500000)⟩, ⟨34, false, (187043/250000)⟩, ⟨25, true, (475023/1000000)⟩, ⟨379, true, (195013/1000000)⟩, ⟨269, true, (40541/200000)⟩, ⟨68, true, (114367/500000)⟩, ⟨157, true, (264041/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 32, [56, 18, 79], ⟨357, false, (503091/1000000)⟩⟩, ⟨.polynomial 69, [19, 14, 5], ⟨39, true, (76879/125000)⟩⟩, ⟨.polynomial 33, [82, 81, 19], ⟨45, true, (187867/500000)⟩⟩, ⟨.polynomial 91, [19, 18, 10], ⟨15, true, (10781/40000)⟩⟩, ⟨.polynomial 101, [79, 24, 68], ⟨247, true, (320761/1000000)⟩⟩, ⟨.polynomial 71, [13, 25, 67], ⟨126, true, (369553/1000000)⟩⟩, ⟨.polynomial 102, [48, 75, 13], ⟨135, true, (763759/1000000)⟩⟩, ⟨.polynomial 40, [76, 11, 30], ⟨139, true, (215163/500000)⟩⟩]
def state64 : List Endpoint := [⟨139, true, (215163/500000)⟩, ⟨135, true, (763759/1000000)⟩, ⟨126, true, (369553/1000000)⟩, ⟨247, true, (320761/1000000)⟩, ⟨15, true, (10781/40000)⟩, ⟨45, true, (187867/500000)⟩, ⟨39, true, (76879/125000)⟩, ⟨357, false, (503091/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 72, [49, 29, 69], ⟨578, true, (181369/500000)⟩⟩, ⟨.polynomial 85, [40, 53], ⟨234, true, (168989/1000000)⟩⟩, ⟨.polynomial 103, [50, 46], ⟨236, false, (84817/200000)⟩⟩, ⟨.polynomial 42, [7], ⟨13, true, (10781/40000)⟩⟩, ⟨.polynomial 44, [36], ⟨135, false, (869991/1000000)⟩⟩, ⟨.polynomial 44, [6], ⟨345, false, (236241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [71, 87, 27, 33, 14, 45, 44], ⟨357, true, (410149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [72, 88, 28, 34, 48, 89, 54], ⟨567, true, (151043/1000000)⟩⟩]
def state65 : List Endpoint := [⟨567, true, (151043/1000000)⟩, ⟨357, true, (410149/1000000)⟩, ⟨345, false, (236241/1000000)⟩, ⟨135, false, (869991/1000000)⟩, ⟨13, true, (10781/40000)⟩, ⟨236, false, (84817/200000)⟩, ⟨234, true, (168989/1000000)⟩, ⟨578, true, (181369/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [72, 86, 49, 42, 4, 3], ⟨136, false, (52003/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,7, false⟩, [73, 87, 50, 43, 35, 16], ⟨367, false, (1421/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [74, 88, 51, 44, 14, 11], ⟨156, true, (80247/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 89, 52, 45, 97, 11, 82], ⟨169, true, (111069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [76, 5, 99, 38, 76], ⟨37, false, (186673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [77, 6, 100, 39, 23, 7], ⟨347, false, (505013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 43, 28, 55, 104, 53, 98], ⟨236, true, (78987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 14, 37, 102, 105, 54, 99], ⟨237, true, (4089/25000)⟩⟩]
def state66 : List Endpoint := [⟨237, true, (4089/25000)⟩, ⟨236, true, (78987/500000)⟩, ⟨347, false, (505013/1000000)⟩, ⟨37, false, (186673/500000)⟩, ⟨169, true, (111069/500000)⟩, ⟨156, true, (80247/250000)⟩, ⟨367, false, (1421/6250)⟩, ⟨136, false, (52003/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [74, 33, 29, 99, 100, 95, 49], ⟨368, true, (99573/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [74, 48, 98, 33, 2, 54, 93], ⟨367, true, (14777/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [4, 90, 0, 36, 56, 91, 61], ⟨569, true, (19297/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 8, 56, 97, 13, 75], ⟨456, false, (81647/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [15, 35, 97, 13, 14, 76], ⟨457, false, (126059/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [28, 13, 3, 99, 100, 95, 57], ⟨468, true, (135047/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,3, true⟩, [13, 92, 4, 99, 82, 19], ⟨237, false, (229859/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [14, 93, 5, 100, 21, 82, 53], ⟨247, false, (49699/100000)⟩⟩]
def state67 : List Endpoint := [⟨247, false, (49699/100000)⟩, ⟨237, false, (229859/500000)⟩, ⟨468, true, (135047/1000000)⟩, ⟨457, false, (126059/500000)⟩, ⟨456, false, (81647/500000)⟩, ⟨569, true, (19297/125000)⟩, ⟨367, true, (14777/100000)⟩, ⟨368, true, (99573/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨247, false, (49699/100000)⟩, ⟨237, false, (229859/500000)⟩, ⟨468, true, (135047/1000000)⟩, ⟨457, false, (126059/500000)⟩, ⟨456, false, (81647/500000)⟩, ⟨569, true, (19297/125000)⟩, ⟨367, true, (14777/100000)⟩, ⟨368, true, (99573/1000000)⟩, ⟨237, true, (4089/25000)⟩, ⟨236, true, (78987/500000)⟩, ⟨37, false, (186673/500000)⟩, ⟨169, true, (111069/500000)⟩, ⟨367, false, (1421/6250)⟩, ⟨136, false, (52003/125000)⟩, ⟨567, true, (151043/1000000)⟩, ⟨357, true, (410149/1000000)⟩, ⟨345, false, (236241/1000000)⟩, ⟨135, false, (869991/1000000)⟩, ⟨13, true, (10781/40000)⟩, ⟨139, true, (215163/500000)⟩, ⟨126, true, (369553/1000000)⟩, ⟨247, true, (320761/1000000)⟩, ⟨15, true, (10781/40000)⟩, ⟨45, true, (187867/500000)⟩, ⟨39, true, (76879/125000)⟩, ⟨357, false, (503091/1000000)⟩, ⟨36, false, (223973/500000)⟩, ⟨34, false, (187043/250000)⟩, ⟨25, true, (475023/1000000)⟩, ⟨379, true, (195013/1000000)⟩, ⟨68, true, (114367/500000)⟩, ⟨157, true, (264041/1000000)⟩, ⟨346, true, (62033/500000)⟩, ⟨146, true, (24787/125000)⟩, ⟨257, true, (196767/1000000)⟩, ⟨37, true, (70101/250000)⟩, ⟨568, true, (120189/1000000)⟩, ⟨345, true, (130009/1000000)⟩, ⟨358, true, (28177/250000)⟩, ⟨359, true, (168789/500000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 42, 43, 44, 50, 53, 56, 59, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 54, 6, 61, 64, 33], ⟨147, true, (49867/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 55, 7, 62, 40, 56, 6], ⟨579, true, (80697/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [15, 56, 8, 63, 21, 13], ⟨179, true, (72927/500000)⟩⟩, ⟨.polynomial 92, [38, 74, 18], ⟨35, true, (783553/1000000)⟩⟩, ⟨.polynomial 96, [77, 34, 6], ⟨48, true, (456781/1000000)⟩⟩, ⟨.polynomial 48, [76, 74, 19], ⟨56, true, (337043/1000000)⟩⟩, ⟨.polynomial 50, [15, 72, 68], ⟨235, true, (171987/500000)⟩⟩, ⟨.polynomial 52, [39, 13, 63], ⟨347, true, (91209/250000)⟩⟩]
def state68 : List Endpoint := [⟨347, true, (91209/250000)⟩, ⟨235, true, (171987/500000)⟩, ⟨56, true, (337043/1000000)⟩, ⟨48, true, (456781/1000000)⟩, ⟨35, true, (783553/1000000)⟩, ⟨179, true, (72927/500000)⟩, ⟨579, true, (80697/500000)⟩, ⟨147, true, (49867/250000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 97, [23, 69, 39], ⟨135, true, (76719/100000)⟩⟩, ⟨.polynomial 53, [71, 69, 14], ⟨359, true, (42547/125000)⟩⟩, ⟨.polynomial 54, [71, 16, 64], ⟨136, true, (33377/100000)⟩⟩, ⟨.polynomial 55, [72, 40, 8], ⟨139, true, (433867/1000000)⟩⟩, ⟨.polynomial 56, [68, 14, 65], ⟨478, true, (321047/1000000)⟩⟩, ⟨.polynomial 57, [27, 49, 66], ⟨578, true, (45529/125000)⟩⟩, ⟨.polynomial 7, [88, 52, 10, 82, 59], ⟨38, true, (22139/200000)⟩⟩, ⟨.polynomial 87, [11, 78, 0, 52, 42], ⟨358, true, (116633/1000000)⟩⟩]
def state69 : List Endpoint := [⟨358, true, (116633/1000000)⟩, ⟨38, true, (22139/200000)⟩, ⟨578, true, (45529/125000)⟩, ⟨478, true, (321047/1000000)⟩, ⟨139, true, (433867/1000000)⟩, ⟨136, true, (33377/100000)⟩, ⟨359, true, (42547/125000)⟩, ⟨135, true, (76719/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 8, [12, 5, 34, 78, 33], ⟨36, true, (329419/1000000)⟩⟩, ⟨.polynomial 74, [2, 77, 41, 24, 43], ⟨389, true, (9981/62500)⟩⟩, ⟨.polynomial 93, [14, 76, 41, 2, 64], ⟨345, true, (8321/62500)⟩⟩, ⟨.polynomial 58, [42, 74, 41, 76, 59], ⟨59, true, (49027/250000)⟩⟩, ⟨.polynomial 88, [81, 31, 8, 74, 33], ⟨179, true, (73323/500000)⟩⟩, ⟨.polynomial 94, [15, 28, 51, 83, 47], ⟨568, true, (122409/1000000)⟩⟩, ⟨.polynomial 98, [89, 36, 88, 78, 26], ⟨267, true, (34747/250000)⟩⟩, ⟨.polynomial 60, [95, 57, 94, 44, 26], ⟨27, true, (190903/1000000)⟩⟩]
def state70 : List Endpoint := [⟨27, true, (190903/1000000)⟩, ⟨267, true, (34747/250000)⟩, ⟨568, true, (122409/1000000)⟩, ⟨179, true, (73323/500000)⟩, ⟨59, true, (49027/250000)⟩, ⟨345, true, (8321/62500)⟩, ⟨389, true, (9981/62500)⟩, ⟨36, true, (329419/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [96, 39, 95, 16, 27], ⟨37, true, (17867/62500)⟩⟩, ⟨.polynomial 61, [97, 40, 96, 17, 35], ⟨457, true, (193047/1000000)⟩⟩, ⟨.polynomial 61, [36, 29, 98, 41, 18], ⟨57, false, (153449/1000000)⟩⟩, ⟨.polynomial 62, [99, 58, 98, 26, 30], ⟨17, true, (5343/31250)⟩⟩, ⟨.polynomial 63, [100, 14, 99, 15, 31], ⟨78, true, (126391/500000)⟩⟩, ⟨.polynomial 64, [84, 4, 17, 100, 19, 1, 46], ⟨79, true, (143831/1000000)⟩⟩, ⟨.polynomial 104, [85, 39, 18, 96, 20, 50, 47], ⟨269, true, (4157/20000)⟩⟩, ⟨.polynomial 65, [27, 96, 21, 7, 11, 39, 78], ⟨257, true, (50613/250000)⟩⟩]
def state71 : List Endpoint := [⟨257, true, (50613/250000)⟩, ⟨269, true, (4157/20000)⟩, ⟨79, true, (143831/1000000)⟩, ⟨78, true, (126391/500000)⟩, ⟨17, true, (5343/31250)⟩, ⟨57, false, (153449/1000000)⟩, ⟨457, true, (193047/1000000)⟩, ⟨37, true, (17867/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 66, [86, 13, 88, 23, 31, 94, 57], ⟨146, true, (25413/125000)⟩⟩, ⟨.polynomial 99, [56, 40, 91, 16, 28, 95, 79], ⟨346, true, (15763/125000)⟩⟩, ⟨.polynomial 95, [32, 0, 63, 93, 24, 90, 59], ⟨469, true, (5577/40000)⟩⟩, ⟨.polynomial 67, [109, 66, 28, 7, 63, 96, 83], ⟨127, true, (36379/250000)⟩⟩, ⟨.polynomial 26, [32, 90, 98, 8, 30, 97, 62], ⟨157, true, (67037/250000)⟩⟩, ⟨.polynomial 68, [60, 90, 108, 39, 109, 15, 40], ⟨68, true, (233567/1000000)⟩⟩, ⟨.polynomial 29, [112, 36, 31, 8, 34, 103, 88], ⟨379, true, (24883/125000)⟩⟩, ⟨.polynomial 30, [15, 110, 7], ⟨25, true, (97271/200000)⟩⟩]
def state72 : List Endpoint := [⟨25, true, (97271/200000)⟩, ⟨379, true, (24883/125000)⟩, ⟨68, true, (233567/1000000)⟩, ⟨157, true, (67037/250000)⟩, ⟨127, true, (36379/250000)⟩, ⟨469, true, (5577/40000)⟩, ⟨346, true, (15763/125000)⟩, ⟨146, true, (25413/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨25, true, (97271/200000)⟩, ⟨379, true, (24883/125000)⟩, ⟨68, true, (233567/1000000)⟩, ⟨157, true, (67037/250000)⟩, ⟨127, true, (36379/250000)⟩, ⟨469, true, (5577/40000)⟩, ⟨346, true, (15763/125000)⟩, ⟨146, true, (25413/125000)⟩, ⟨257, true, (50613/250000)⟩, ⟨269, true, (4157/20000)⟩, ⟨79, true, (143831/1000000)⟩, ⟨78, true, (126391/500000)⟩, ⟨17, true, (5343/31250)⟩, ⟨57, false, (153449/1000000)⟩, ⟨457, true, (193047/1000000)⟩, ⟨37, true, (17867/62500)⟩, ⟨27, true, (190903/1000000)⟩, ⟨267, true, (34747/250000)⟩, ⟨568, true, (122409/1000000)⟩, ⟨179, true, (73323/500000)⟩, ⟨345, true, (8321/62500)⟩, ⟨389, true, (9981/62500)⟩, ⟨36, true, (329419/1000000)⟩, ⟨358, true, (116633/1000000)⟩, ⟨478, true, (321047/1000000)⟩, ⟨136, true, (33377/100000)⟩, ⟨359, true, (42547/125000)⟩, ⟨235, true, (171987/500000)⟩, ⟨56, true, (337043/1000000)⟩, ⟨579, true, (80697/500000)⟩, ⟨247, false, (49699/100000)⟩, ⟨237, false, (229859/500000)⟩, ⟨457, false, (126059/500000)⟩, ⟨569, true, (19297/125000)⟩, ⟨367, false, (1421/6250)⟩, ⟨567, true, (151043/1000000)⟩, ⟨357, true, (410149/1000000)⟩, ⟨345, false, (236241/1000000)⟩, ⟨45, true, (187867/500000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (105496209/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 29, 30, 33, 34, 38, 40, 41, 43, 45, 52, 54, 55, 56, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 79, [47, 38, 37], ⟨34, false, (368501/500000)⟩⟩, ⟨.polynomial 31, [48, 29, 62], ⟨36, false, (111613/250000)⟩⟩, ⟨.polynomial 32, [17, 72, 38], ⟨35, true, (789021/1000000)⟩⟩, ⟨.polynomial 32, [50, 18, 73], ⟨357, false, (497623/1000000)⟩⟩, ⟨.polynomial 69, [19, 14, 5], ⟨39, true, (628767/1000000)⟩⟩, ⟨.polynomial 33, [76, 75, 19], ⟨45, true, (379047/1000000)⟩⟩, ⟨.polynomial 91, [19, 18, 9], ⟨15, true, (11427/40000)⟩⟩, ⟨.polynomial 101, [73, 24, 62], ⟨247, true, (81247/250000)⟩⟩]
def state73 : List Endpoint := [⟨247, true, (81247/250000)⟩, ⟨15, true, (11427/40000)⟩, ⟨45, true, (379047/1000000)⟩, ⟨39, true, (628767/1000000)⟩, ⟨357, false, (497623/1000000)⟩, ⟨35, true, (789021/1000000)⟩, ⟨36, false, (111613/250000)⟩, ⟨34, false, (368501/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 71, [12, 25, 61], ⟨126, true, (11797/31250)⟩⟩, ⟨.polynomial 102, [45, 69, 12], ⟨135, true, (771297/1000000)⟩⟩, ⟨.polynomial 40, [70, 11, 29], ⟨139, true, (43871/100000)⟩⟩, ⟨.polynomial 72, [46, 29, 63], ⟨578, true, (91613/250000)⟩⟩, ⟨.polynomial 103, [46, 43], ⟨236, false, (412919/1000000)⟩⟩, ⟨.polynomial 86, [45, 43], ⟨245, false, (490327/1000000)⟩⟩, ⟨.polynomial 42, [7], ⟨13, true, (11427/40000)⟩⟩, ⟨.polynomial 44, [35], ⟨135, false, (54179/62500)⟩⟩]
def state74 : List Endpoint := [⟨135, false, (54179/62500)⟩, ⟨13, true, (11427/40000)⟩, ⟨245, false, (490327/1000000)⟩, ⟨236, false, (412919/1000000)⟩, ⟨578, true, (91613/250000)⟩, ⟨139, true, (43871/100000)⟩, ⟨135, true, (771297/1000000)⟩, ⟨126, true, (11797/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 44, [6], ⟨345, false, (228703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [65, 81, 27, 33, 14, 44, 43], ⟨357, true, (82753/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [66, 82, 28, 34, 46, 83, 51], ⟨567, true, (152787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [66, 80, 47, 41, 4, 3], ⟨136, false, (82247/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [67, 81, 48, 42, 13, 10], ⟨156, true, (163451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 82, 49, 43, 90, 10, 75], ⟨169, true, (225937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [69, 4, 92, 37, 73, 71], ⟨27, false, (335657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 5, 93, 38, 70], ⟨37, false, (36973/100000)⟩⟩]
def state75 : List Endpoint := [⟨37, false, (36973/100000)⟩, ⟨27, false, (335657/1000000)⟩, ⟨169, true, (225937/1000000)⟩, ⟨156, true, (163451/500000)⟩, ⟨136, false, (82247/200000)⟩, ⟨567, true, (152787/1000000)⟩, ⟨357, true, (82753/200000)⟩, ⟨345, false, (228703/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [71, 6, 94, 39, 23, 7], ⟨347, false, (24651/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [72, 7, 95, 40, 19, 45], ⟨457, true, (96531/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 44, 28, 54, 99, 53, 93], ⟨236, true, (159879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 15, 38, 97, 100, 54, 94], ⟨237, true, (165381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, true⟩, [58, 83, 45, 94, 78, 5], ⟨26, false, (30911/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 34, 38, 95, 96, 91, 50], ⟨368, true, (25019/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [70, 49, 94, 34, 3, 55, 89], ⟨367, true, (148941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [6, 86, 0, 37, 57, 87, 60], ⟨569, true, (157157/1000000)⟩⟩]
def state76 : List Endpoint := [⟨569, true, (157157/1000000)⟩, ⟨367, true, (148941/1000000)⟩, ⟨368, true, (25019/250000)⟩, ⟨26, false, (30911/62500)⟩, ⟨237, true, (165381/1000000)⟩, ⟨236, true, (159879/1000000)⟩, ⟨457, true, (96531/500000)⟩, ⟨347, false, (24651/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨569, true, (157157/1000000)⟩, ⟨367, true, (148941/1000000)⟩, ⟨368, true, (25019/250000)⟩, ⟨26, false, (30911/62500)⟩, ⟨237, true, (165381/1000000)⟩, ⟨236, true, (159879/1000000)⟩, ⟨457, true, (96531/500000)⟩, ⟨37, false, (36973/100000)⟩, ⟨169, true, (225937/1000000)⟩, ⟨156, true, (163451/500000)⟩, ⟨136, false, (82247/200000)⟩, ⟨567, true, (152787/1000000)⟩, ⟨357, true, (82753/200000)⟩, ⟨345, false, (228703/1000000)⟩, ⟨135, false, (54179/62500)⟩, ⟨13, true, (11427/40000)⟩, ⟨245, false, (490327/1000000)⟩, ⟨236, false, (412919/1000000)⟩, ⟨139, true, (43871/100000)⟩, ⟨126, true, (11797/31250)⟩, ⟨247, true, (81247/250000)⟩, ⟨15, true, (11427/40000)⟩, ⟨39, true, (628767/1000000)⟩, ⟨357, false, (497623/1000000)⟩, ⟨36, false, (111613/250000)⟩, ⟨34, false, (368501/500000)⟩, ⟨25, true, (97271/200000)⟩, ⟨379, true, (24883/125000)⟩, ⟨68, true, (233567/1000000)⟩, ⟨157, true, (67037/250000)⟩, ⟨346, true, (15763/125000)⟩, ⟨146, true, (25413/125000)⟩, ⟨257, true, (50613/250000)⟩, ⟨37, true, (17867/62500)⟩, ⟨568, true, (122409/1000000)⟩, ⟨345, true, (8321/62500)⟩, ⟨358, true, (116633/1000000)⟩, ⟨478, true, (321047/1000000)⟩, ⟨136, true, (33377/100000)⟩, ⟨359, true, (42547/125000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 38, 39, 40, 47, 50, 52, 55, 56, 57, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 9, 38, 60, 13, 40], ⟨456, false, (159031/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [15, 30, 60, 13, 14, 41], ⟨457, false, (249261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [16, 31, 61, 14, 16], ⟨157, false, (360099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [26, 14, 4, 63, 64, 59, 40], ⟨468, true, (135619/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,3, true⟩, [14, 56, 5, 63, 48, 21], ⟨237, false, (22743/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 57, 6, 64, 67, 36], ⟨147, true, (202923/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 58, 7, 65, 45, 59, 6], ⟨579, true, (40863/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [17, 59, 8, 66, 25, 15], ⟨179, true, (37577/250000)⟩⟩]
def state77 : List Endpoint := [⟨179, true, (37577/250000)⟩, ⟨579, true, (40863/250000)⟩, ⟨147, true, (202923/1000000)⟩, ⟨237, false, (22743/50000)⟩, ⟨468, true, (135619/1000000)⟩, ⟨157, false, (360099/1000000)⟩, ⟨457, false, (249261/1000000)⟩, ⟨456, false, (159031/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 92, [41, 77, 20], ⟨35, true, (792637/1000000)⟩⟩, ⟨.polynomial 46, [79, 78, 15], ⟨45, true, (189531/500000)⟩⟩, ⟨.polynomial 96, [81, 38, 6], ⟨48, true, (231093/500000)⟩⟩, ⟨.polynomial 48, [80, 78, 22], ⟨56, true, (338787/1000000)⟩⟩, ⟨.polynomial 50, [17, 76, 72], ⟨235, true, (345879/1000000)⟩⟩, ⟨.polynomial 52, [43, 14, 67], ⟨347, true, (73609/200000)⟩⟩, ⟨.polynomial 97, [26, 73, 43], ⟨135, true, (774913/1000000)⟩⟩, ⟨.polynomial 53, [75, 73, 15], ⟨359, true, (343157/1000000)⟩⟩]
def state78 : List Endpoint := [⟨359, true, (343157/1000000)⟩, ⟨135, true, (774913/1000000)⟩, ⟨347, true, (73609/200000)⟩, ⟨235, true, (345879/1000000)⟩, ⟨56, true, (338787/1000000)⟩, ⟨48, true, (231093/500000)⟩, ⟨45, true, (189531/500000)⟩, ⟨35, true, (792637/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 54, [75, 17, 68], ⟨136, true, (334941/1000000)⟩⟩, ⟨.polynomial 55, [76, 44, 9], ⟨139, true, (110593/250000)⟩⟩, ⟨.polynomial 56, [72, 14, 69], ⟨478, true, (321619/1000000)⟩⟩, ⟨.polynomial 57, [30, 53, 70], ⟨578, true, (92049/250000)⟩⟩, ⟨.polynomial 7, [92, 56, 11, 86, 65], ⟨38, true, (56151/500000)⟩⟩, ⟨.polynomial 87, [12, 82, 0, 56, 46], ⟨358, true, (120307/1000000)⟩⟩, ⟨.polynomial 8, [13, 5, 37, 82, 36], ⟨36, true, (336909/1000000)⟩⟩, ⟨.polynomial 74, [2, 81, 45, 25, 47], ⟨389, true, (10271/62500)⟩⟩]
def state79 : List Endpoint := [⟨389, true, (10271/62500)⟩, ⟨36, true, (336909/1000000)⟩, ⟨358, true, (120307/1000000)⟩, ⟨38, true, (56151/500000)⟩, ⟨578, true, (92049/250000)⟩, ⟨478, true, (321619/1000000)⟩, ⟨139, true, (110593/250000)⟩, ⟨136, true, (334941/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 93, [15, 80, 14, 2, 70], ⟨345, true, (34033/250000)⟩⟩, ⟨.polynomial 58, [15, 78, 46, 80, 65], ⟨59, true, (202027/1000000)⟩⟩, ⟨.polynomial 88, [85, 34, 8, 78, 36], ⟨179, true, (4723/31250)⟩⟩, ⟨.polynomial 59, [30, 26, 98, 91, 15], ⟨246, false, (25829/125000)⟩⟩, ⟨.polynomial 98, [93, 39, 92, 82, 27], ⟨267, true, (71867/500000)⟩⟩, ⟨.polynomial 60, [99, 61, 98, 49, 27], ⟨27, true, (196789/1000000)⟩⟩, ⟨.polynomial 61, [100, 42, 99, 16, 28], ⟨37, true, (58339/200000)⟩⟩, ⟨.polynomial 61, [101, 43, 100, 17, 38], ⟨457, true, (49163/250000)⟩⟩]
def state80 : List Endpoint := [⟨457, true, (49163/250000)⟩, ⟨37, true, (58339/200000)⟩, ⟨27, true, (196789/1000000)⟩, ⟨267, true, (71867/500000)⟩, ⟨246, false, (25829/125000)⟩, ⟨179, true, (4723/31250)⟩, ⟨59, true, (202027/1000000)⟩, ⟨345, true, (34033/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 61, [39, 30, 102, 44, 18], ⟨57, false, (2917/20000)⟩⟩, ⟨.polynomial 62, [103, 62, 102, 27, 31], ⟨17, true, (175757/1000000)⟩⟩, ⟨.polynomial 63, [104, 14, 103, 15, 32], ⟨78, true, (257371/1000000)⟩⟩, ⟨.polynomial 105, [95, 24, 37, 25, 13, 106, 60], ⟨568, true, (4999/40000)⟩⟩, ⟨.polynomial 64, [89, 5, 18, 105, 20, 2, 50], ⟨79, true, (18541/125000)⟩⟩, ⟨.polynomial 104, [90, 42, 19, 101, 21, 56, 51], ⟨269, true, (4281/20000)⟩⟩, ⟨.polynomial 65, [29, 101, 22, 8, 12, 42, 85], ⟨257, true, (20809/100000)⟩⟩, ⟨.polynomial 66, [91, 14, 93, 24, 33, 99, 62], ⟨146, true, (208187/1000000)⟩⟩]
def state81 : List Endpoint := [⟨146, true, (208187/1000000)⟩, ⟨257, true, (20809/100000)⟩, ⟨269, true, (4281/20000)⟩, ⟨79, true, (18541/125000)⟩, ⟨568, true, (4999/40000)⟩, ⟨78, true, (257371/1000000)⟩, ⟨17, true, (175757/1000000)⟩, ⟨57, false, (2917/20000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨146, true, (208187/1000000)⟩, ⟨257, true, (20809/100000)⟩, ⟨269, true, (4281/20000)⟩, ⟨79, true, (18541/125000)⟩, ⟨568, true, (4999/40000)⟩, ⟨78, true, (257371/1000000)⟩, ⟨17, true, (175757/1000000)⟩, ⟨57, false, (2917/20000)⟩, ⟨457, true, (49163/250000)⟩, ⟨37, true, (58339/200000)⟩, ⟨27, true, (196789/1000000)⟩, ⟨267, true, (71867/500000)⟩, ⟨246, false, (25829/125000)⟩, ⟨179, true, (4723/31250)⟩, ⟨345, true, (34033/250000)⟩, ⟨389, true, (10271/62500)⟩, ⟨36, true, (336909/1000000)⟩, ⟨358, true, (120307/1000000)⟩, ⟨478, true, (321619/1000000)⟩, ⟨139, true, (110593/250000)⟩, ⟨136, true, (334941/1000000)⟩, ⟨359, true, (343157/1000000)⟩, ⟨235, true, (345879/1000000)⟩, ⟨56, true, (338787/1000000)⟩, ⟨48, true, (231093/500000)⟩, ⟨45, true, (189531/500000)⟩, ⟨35, true, (792637/1000000)⟩, ⟨579, true, (40863/250000)⟩, ⟨237, false, (22743/50000)⟩, ⟨468, true, (135619/1000000)⟩, ⟨157, false, (360099/1000000)⟩, ⟨457, false, (249261/1000000)⟩, ⟨569, true, (157157/1000000)⟩, ⟨368, true, (25019/250000)⟩, ⟨567, true, (152787/1000000)⟩, ⟨357, true, (82753/200000)⟩, ⟨345, false, (228703/1000000)⟩, ⟨135, false, (54179/62500)⟩, ⟨245, false, (490327/1000000)⟩, ⟨36, false, (111613/250000)⟩, ⟨25, true, (97271/200000)⟩, ⟨157, true, (67037/250000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 40, 42, 51, 52, 53, 54, 56, 64, 66, 69, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 99, [25, 33, 56, 16, 24, 60, 46], ⟨346, true, (32017/250000)⟩⟩, ⟨.polynomial 76, [54, 0, 20, 58, 22, 1, 38], ⟨469, true, (143611/1000000)⟩⟩, ⟨.polynomial 67, [74, 43, 24, 8, 42, 61, 50], ⟨127, true, (37353/250000)⟩⟩, ⟨.polynomial 26, [29, 55, 63, 9, 26, 62, 33], ⟨36, true, (67519/200000)⟩⟩, ⟨.polynomial 26, [30, 56, 64, 10, 27, 63, 43], ⟨157, true, (272297/1000000)⟩⟩, ⟨.polynomial 68, [30, 56, 74, 34, 75, 9, 36], ⟨68, true, (238657/1000000)⟩⟩, ⟨.polynomial 29, [78, 33, 28, 9, 32, 69, 56], ⟨379, true, (203217/1000000)⟩⟩, ⟨.polynomial 30, [17, 76, 8], ⟨25, true, (497879/1000000)⟩⟩]
def state82 : List Endpoint := [⟨25, true, (497879/1000000)⟩, ⟨379, true, (203217/1000000)⟩, ⟨68, true, (238657/1000000)⟩, ⟨157, true, (272297/1000000)⟩, ⟨36, true, (67519/200000)⟩, ⟨127, true, (37353/250000)⟩, ⟨469, true, (143611/1000000)⟩, ⟨346, true, (32017/250000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 79, [56, 33, 44], ⟨34, false, (90767/125000)⟩⟩, ⟨.polynomial 31, [57, 32, 69], ⟨36, false, (111177/250000)⟩⟩, ⟨.polynomial 32, [19, 79, 45], ⟨35, true, (39923/50000)⟩⟩, ⟨.polynomial 32, [59, 20, 80], ⟨357, false, (2459/5000)⟩⟩, ⟨.polynomial 33, [82, 81, 20], ⟨45, true, (95663/250000)⟩⟩, ⟨.polynomial 91, [20, 19, 8], ⟨15, true, (75551/250000)⟩⟩, ⟨.polynomial 106, [42, 15, 2], ⟨235, false, (73857/100000)⟩⟩, ⟨.polynomial 101, [80, 26, 69], ⟨247, true, (164867/500000)⟩⟩]
def state83 : List Endpoint := [⟨247, true, (164867/500000)⟩, ⟨235, false, (73857/100000)⟩, ⟨15, true, (75551/250000)⟩, ⟨45, true, (95663/250000)⟩, ⟨357, false, (2459/5000)⟩, ⟨35, true, (39923/50000)⟩, ⟨36, false, (111177/250000)⟩, ⟨34, false, (90767/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 102, [51, 75, 11], ⟨135, true, (389531/500000)⟩⟩, ⟨.polynomial 40, [76, 10, 30], ⟨139, true, (447353/1000000)⟩⟩, ⟨.polynomial 72, [52, 22, 69], ⟨578, true, (185381/500000)⟩⟩, ⟨.polynomial 85, [41, 57], ⟨234, true, (90049/500000)⟩⟩, ⟨.polynomial 42, [6], ⟨13, true, (75551/250000)⟩⟩, ⟨.polynomial 44, [35], ⟨135, false, (215967/250000)⟩⟩, ⟨.polynomial 44, [5], ⟨345, false, (110469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [72, 86, 26, 33, 12, 45, 44], ⟨357, true, (26089/62500)⟩⟩]
def state84 : List Endpoint := [⟨357, true, (26089/62500)⟩, ⟨345, false, (110469/500000)⟩, ⟨135, false, (215967/250000)⟩, ⟨13, true, (75551/250000)⟩, ⟨234, true, (90049/500000)⟩, ⟨578, true, (185381/500000)⟩, ⟨139, true, (447353/1000000)⟩, ⟨135, true, (389531/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [73, 87, 27, 34, 47, 88, 56], ⟨567, true, (19331/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [73, 85, 48, 21, 4, 3], ⟨136, false, (101559/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 86, 49, 22, 94, 8, 79], ⟨169, true, (114983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [75, 3, 96, 36, 75], ⟨37, false, (366071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [76, 4, 97, 37, 19, 5], ⟨347, false, (240481/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [77, 5, 98, 38, 16, 43], ⟨457, true, (196679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 34, 24, 53, 102, 52, 96], ⟨236, true, (32371/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 12, 36, 100, 103, 53, 97], ⟨237, true, (83627/500000)⟩⟩]
def state85 : List Endpoint := [⟨237, true, (83627/500000)⟩, ⟨236, true, (32371/200000)⟩, ⟨457, true, (196679/1000000)⟩, ⟨347, false, (240481/500000)⟩, ⟨37, false, (366071/1000000)⟩, ⟨169, true, (114983/500000)⟩, ⟨136, false, (101559/250000)⟩, ⟨567, true, (19331/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨237, true, (83627/500000)⟩, ⟨236, true, (32371/200000)⟩, ⟨457, true, (196679/1000000)⟩, ⟨347, false, (240481/500000)⟩, ⟨37, false, (366071/1000000)⟩, ⟨169, true, (114983/500000)⟩, ⟨136, false, (101559/250000)⟩, ⟨567, true, (19331/125000)⟩, ⟨357, true, (26089/62500)⟩, ⟨345, false, (110469/500000)⟩, ⟨135, false, (215967/250000)⟩, ⟨13, true, (75551/250000)⟩, ⟨234, true, (90049/500000)⟩, ⟨139, true, (447353/1000000)⟩, ⟨247, true, (164867/500000)⟩, ⟨235, false, (73857/100000)⟩, ⟨15, true, (75551/250000)⟩, ⟨357, false, (2459/5000)⟩, ⟨36, false, (111177/250000)⟩, ⟨34, false, (90767/125000)⟩, ⟨25, true, (497879/1000000)⟩, ⟨379, true, (203217/1000000)⟩, ⟨68, true, (238657/1000000)⟩, ⟨157, true, (272297/1000000)⟩, ⟨127, true, (37353/250000)⟩, ⟨469, true, (143611/1000000)⟩, ⟨346, true, (32017/250000)⟩, ⟨146, true, (208187/1000000)⟩, ⟨257, true, (20809/100000)⟩, ⟨269, true, (4281/20000)⟩, ⟨568, true, (4999/40000)⟩, ⟨37, true, (58339/200000)⟩, ⟨246, false, (25829/125000)⟩, ⟨179, true, (4723/31250)⟩, ⟨345, true, (34033/250000)⟩, ⟨389, true, (10271/62500)⟩, ⟨358, true, (120307/1000000)⟩, ⟨478, true, (321619/1000000)⟩, ⟨136, true, (334941/1000000)⟩, ⟨359, true, (343157/1000000)⟩, ⟨579, true, (40863/250000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 41, 44, 45, 46, 47, 49, 50, 52, 53, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [43, 25, 29, 63, 64, 59, 35], ⟨368, true, (100569/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [43, 34, 62, 25, 2, 39, 57], ⟨367, true, (150171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [5, 55, 0, 28, 41, 56, 42], ⟨569, true, (16013/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [13, 26, 60, 11, 12, 44], ⟨457, false, (123123/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [14, 27, 61, 12, 14], ⟨157, false, (88361/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [22, 12, 3, 63, 64, 60, 42], ⟨468, true, (17029/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [12, 57, 4, 63, 18, 50, 38], ⟨247, false, (60157/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 58, 5, 64, 67, 34], ⟨147, true, (103269/500000)⟩⟩]
def state86 : List Endpoint := [⟨147, true, (103269/500000)⟩, ⟨247, false, (60157/125000)⟩, ⟨468, true, (17029/125000)⟩, ⟨157, false, (88361/250000)⟩, ⟨457, false, (123123/500000)⟩, ⟨569, true, (16013/100000)⟩, ⟨367, true, (150171/1000000)⟩, ⟨368, true, (100569/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 59, 6, 65, 47, 60, 5], ⟨579, true, (41409/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [15, 60, 7, 66, 22, 14], ⟨179, true, (155059/1000000)⟩⟩, ⟨.polynomial 92, [41, 76, 18], ⟨35, true, (802119/1000000)⟩⟩, ⟨.polynomial 46, [78, 77, 13], ⟨45, true, (382679/1000000)⟩⟩, ⟨.polynomial 96, [80, 34, 6], ⟨48, true, (467889/1000000)⟩⟩, ⟨.polynomial 48, [79, 78, 20], ⟨56, true, (42581/125000)⟩⟩, ⟨.polynomial 50, [15, 76, 72], ⟨235, true, (69571/200000)⟩⟩, ⟨.polynomial 52, [41, 13, 68], ⟨347, true, (371239/1000000)⟩⟩]
def state87 : List Endpoint := [⟨347, true, (371239/1000000)⟩, ⟨235, true, (69571/200000)⟩, ⟨56, true, (42581/125000)⟩, ⟨48, true, (467889/1000000)⟩, ⟨45, true, (382679/1000000)⟩, ⟨35, true, (802119/1000000)⟩, ⟨179, true, (155059/1000000)⟩, ⟨579, true, (41409/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 97, [24, 73, 39], ⟨135, true, (782721/1000000)⟩⟩, ⟨.polynomial 53, [75, 73, 14], ⟨359, true, (34613/100000)⟩⟩, ⟨.polynomial 54, [75, 16, 69], ⟨136, true, (336171/1000000)⟩⟩, ⟨.polynomial 55, [76, 40, 9], ⟨139, true, (112819/250000)⟩⟩, ⟨.polynomial 56, [73, 14, 70], ⟨478, true, (40279/125000)⟩⟩, ⟨.polynomial 57, [28, 51, 71], ⟨578, true, (372623/1000000)⟩⟩, ⟨.polynomial 7, [91, 58, 11, 86, 37], ⟨38, true, (2323/20000)⟩⟩, ⟨.polynomial 87, [12, 82, 0, 57, 42], ⟨358, true, (62253/500000)⟩⟩]
def state88 : List Endpoint := [⟨358, true, (62253/500000)⟩, ⟨38, true, (2323/20000)⟩, ⟨578, true, (372623/1000000)⟩, ⟨478, true, (40279/125000)⟩, ⟨139, true, (112819/250000)⟩, ⟨136, true, (336171/1000000)⟩, ⟨359, true, (34613/100000)⟩, ⟨135, true, (782721/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 8, [13, 5, 35, 82, 34], ⟨36, true, (13787/40000)⟩⟩, ⟨.polynomial 93, [14, 80, 13, 1, 70], ⟨345, true, (34867/250000)⟩⟩, ⟨.polynomial 58, [14, 78, 42, 80, 67], ⟨59, true, (4163/20000)⟩⟩, ⟨.polynomial 88, [84, 32, 7, 78, 33], ⟨179, true, (155957/1000000)⟩⟩, ⟨.polynomial 60, [95, 56, 94, 42, 24], ⟨27, true, (2539/12500)⟩⟩, ⟨.polynomial 61, [96, 37, 95, 13, 25], ⟨37, true, (59571/200000)⟩⟩, ⟨.polynomial 61, [97, 38, 96, 14, 34], ⟨457, true, (200359/1000000)⟩⟩, ⟨.polynomial 61, [35, 27, 98, 39, 15], ⟨57, false, (138249/1000000)⟩⟩]
def state89 : List Endpoint := [⟨57, false, (138249/1000000)⟩, ⟨457, true, (200359/1000000)⟩, ⟨37, true, (59571/200000)⟩, ⟨27, true, (2539/12500)⟩, ⟨179, true, (155957/1000000)⟩, ⟨59, true, (4163/20000)⟩, ⟨345, true, (34867/250000)⟩, ⟨36, true, (13787/40000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨57, false, (138249/1000000)⟩, ⟨457, true, (200359/1000000)⟩, ⟨37, true, (59571/200000)⟩, ⟨27, true, (2539/12500)⟩, ⟨179, true, (155957/1000000)⟩, ⟨59, true, (4163/20000)⟩, ⟨345, true, (34867/250000)⟩, ⟨36, true, (13787/40000)⟩, ⟨358, true, (62253/500000)⟩, ⟨578, true, (372623/1000000)⟩, ⟨478, true, (40279/125000)⟩, ⟨139, true, (112819/250000)⟩, ⟨359, true, (34613/100000)⟩, ⟨135, true, (782721/1000000)⟩, ⟨235, true, (69571/200000)⟩, ⟨56, true, (42581/125000)⟩, ⟨48, true, (467889/1000000)⟩, ⟨45, true, (382679/1000000)⟩, ⟨35, true, (802119/1000000)⟩, ⟨579, true, (41409/250000)⟩, ⟨147, true, (103269/500000)⟩, ⟨247, false, (60157/125000)⟩, ⟨468, true, (17029/125000)⟩, ⟨157, false, (88361/250000)⟩, ⟨457, false, (123123/500000)⟩, ⟨569, true, (16013/100000)⟩, ⟨368, true, (100569/1000000)⟩, ⟨237, true, (83627/500000)⟩, ⟨236, true, (32371/200000)⟩, ⟨37, false, (366071/1000000)⟩, ⟨567, true, (19331/125000)⟩, ⟨357, true, (26089/62500)⟩, ⟨345, false, (110469/500000)⟩, ⟨135, false, (215967/250000)⟩, ⟨357, false, (2459/5000)⟩, ⟨36, false, (111177/250000)⟩, ⟨34, false, (90767/125000)⟩, ⟨25, true, (497879/1000000)⟩, ⟨157, true, (272297/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 39, 40, 41, 42, 49, 50, 51, 52, 55, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 107, [29, 23, 59, 52, 31], ⟨17, false, (289243/1000000)⟩⟩, ⟨.polynomial 62, [61, 39, 60, 21, 25], ⟨17, true, (90421/500000)⟩⟩, ⟨.polynomial 108, [62, 32, 61, 50, 26], ⟨67, true, (93529/1000000)⟩⟩, ⟨.polynomial 63, [63, 12, 62, 13, 27], ⟨78, true, (131213/500000)⟩⟩, ⟨.polynomial 109, [35, 50, 56, 34, 27], ⟨367, true, (75263/500000)⟩⟩, ⟨.polynomial 105, [58, 21, 31, 22, 13, 66, 41], ⟨568, true, (128871/1000000)⟩⟩, ⟨.polynomial 110, [19, 66, 61, 65, 38, 5, 35], ⟨145, true, (20059/100000)⟩⟩, ⟨.polynomial 64, [54, 9, 18, 66, 19, 5, 40], ⟨79, true, (76553/500000)⟩⟩]
def state90 : List Endpoint := [⟨79, true, (76553/500000)⟩, ⟨145, true, (20059/100000)⟩, ⟨568, true, (128871/1000000)⟩, ⟨367, true, (75263/500000)⟩, ⟨78, true, (131213/500000)⟩, ⟨67, true, (93529/1000000)⟩, ⟨17, true, (90421/500000)⟩, ⟨17, false, (289243/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 65, [26, 64, 20, 11, 13, 35, 49], ⟨257, true, (214119/1000000)⟩⟩, ⟨.polynomial 66, [55, 15, 57, 22, 29, 62, 43], ⟨146, true, (213443/1000000)⟩⟩, ⟨.polynomial 99, [27, 36, 60, 17, 26, 63, 50], ⟨346, true, (1041/8000)⟩⟩, ⟨.polynomial 67, [73, 49, 25, 9, 48, 63, 53], ⟨127, true, (15349/100000)⟩⟩, ⟨.polynomial 26, [30, 58, 65, 10, 27, 64, 35], ⟨36, true, (174137/500000)⟩⟩, ⟨.polynomial 26, [31, 59, 66, 11, 28, 65, 48], ⟨157, true, (276801/1000000)⟩⟩, ⟨.polynomial 68, [31, 59, 73, 36, 74, 8, 38], ⟨68, true, (30581/125000)⟩⟩, ⟨.polynomial 29, [77, 34, 29, 7, 33, 71, 59], ⟨379, true, (207623/1000000)⟩⟩]
def state91 : List Endpoint := [⟨379, true, (207623/1000000)⟩, ⟨68, true, (30581/125000)⟩, ⟨157, true, (276801/1000000)⟩, ⟨36, true, (174137/500000)⟩, ⟨127, true, (15349/100000)⟩, ⟨346, true, (1041/8000)⟩, ⟨146, true, (213443/1000000)⟩, ⟨257, true, (214119/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 30, [19, 75, 7], ⟨25, true, (510239/1000000)⟩⟩, ⟨.polynomial 111, [20, 9, 73], ⟨29, true, (224613/500000)⟩⟩, ⟨.polynomial 79, [60, 35, 50], ⟨34, false, (357377/500000)⟩⟩, ⟨.polynomial 112, [6, 80, 8], ⟨34, true, (571399/1000000)⟩⟩, ⟨.polynomial 32, [22, 79, 51], ⟨35, true, (808279/1000000)⟩⟩, ⟨.polynomial 32, [63, 23, 80], ⟨357, false, (12141/25000)⟩⟩, ⟨.polynomial 69, [24, 14, 6], ⟨39, true, (82323/125000)⟩⟩, ⟨.polynomial 33, [83, 82, 24], ⟨45, true, (386359/1000000)⟩⟩]
def state92 : List Endpoint := [⟨45, true, (386359/1000000)⟩, ⟨39, true, (82323/125000)⟩, ⟨357, false, (12141/25000)⟩, ⟨35, true, (808279/1000000)⟩, ⟨34, true, (571399/1000000)⟩, ⟨34, false, (357377/500000)⟩, ⟨29, true, (224613/500000)⟩, ⟨25, true, (510239/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 81, [84, 22, 44], ⟨14, true, (24019/50000)⟩⟩, ⟨.polynomial 113, [86, 10, 47], ⟨48, true, (11847/25000)⟩⟩, ⟨.polynomial 91, [26, 24, 12], ⟨15, true, (159697/500000)⟩⟩, ⟨.polynomial 34, [86, 24, 57], ⟨56, true, (341177/1000000)⟩⟩, ⟨.polynomial 114, [87, 24, 37], ⟨58, true, (728049/1000000)⟩⟩, ⟨.polynomial 70, [27, 26, 75], ⟨16, true, (367371/1000000)⟩⟩, ⟨.polynomial 115, [21, 18, 16], ⟨125, true, (64441/100000)⟩⟩, ⟨.polynomial 82, [19, 87, 35], ⟨129, true, (402447/1000000)⟩⟩]
def state93 : List Endpoint := [⟨129, true, (402447/1000000)⟩, ⟨125, true, (64441/100000)⟩, ⟨16, true, (367371/1000000)⟩, ⟨58, true, (728049/1000000)⟩, ⟨56, true, (341177/1000000)⟩, ⟨15, true, (159697/500000)⟩, ⟨48, true, (11847/25000)⟩, ⟨14, true, (24019/50000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨129, true, (402447/1000000)⟩, ⟨125, true, (64441/100000)⟩, ⟨16, true, (367371/1000000)⟩, ⟨58, true, (728049/1000000)⟩, ⟨56, true, (341177/1000000)⟩, ⟨15, true, (159697/500000)⟩, ⟨48, true, (11847/25000)⟩, ⟨14, true, (24019/50000)⟩, ⟨45, true, (386359/1000000)⟩, ⟨39, true, (82323/125000)⟩, ⟨357, false, (12141/25000)⟩, ⟨35, true, (808279/1000000)⟩, ⟨34, true, (571399/1000000)⟩, ⟨34, false, (357377/500000)⟩, ⟨29, true, (224613/500000)⟩, ⟨25, true, (510239/1000000)⟩, ⟨68, true, (30581/125000)⟩, ⟨157, true, (276801/1000000)⟩, ⟨36, true, (174137/500000)⟩, ⟨346, true, (1041/8000)⟩, ⟨146, true, (213443/1000000)⟩, ⟨79, true, (76553/500000)⟩, ⟨145, true, (20059/100000)⟩, ⟨568, true, (128871/1000000)⟩, ⟨367, true, (75263/500000)⟩, ⟨78, true, (131213/500000)⟩, ⟨67, true, (93529/1000000)⟩, ⟨17, true, (90421/500000)⟩, ⟨37, true, (59571/200000)⟩, ⟨27, true, (2539/12500)⟩, ⟨345, true, (34867/250000)⟩, ⟨478, true, (40279/125000)⟩, ⟨359, true, (34613/100000)⟩, ⟨235, true, (69571/200000)⟩, ⟨579, true, (41409/250000)⟩, ⟨247, false, (60157/125000)⟩, ⟨457, false, (123123/500000)⟩, ⟨569, true, (16013/100000)⟩, ⟨236, true, (32371/200000)⟩, ⟨567, true, (19331/125000)⟩, ⟨357, true, (26089/62500)⟩, ⟨145, false, (153/500)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 34, 35, 38, 42, 44, 46, 51, 53, 56, 57, 60, 62, 63, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 36, [19, 24, 48], ⟨347, true, (373651/1000000)⟩⟩, ⟨.polynomial 102, [41, 53, 18], ⟨135, true, (31489/40000)⟩⟩, ⟨.polynomial 39, [54, 26, 48], ⟨136, true, (168263/500000)⟩⟩, ⟨.polynomial 72, [42, 26, 48], ⟨578, true, (376519/1000000)⟩⟩, ⟨.polynomial 86, [40, 39], ⟨245, false, (232499/500000)⟩⟩, ⟨.polynomial 42, [10], ⟨13, true, (159697/500000)⟩⟩, ⟨.polynomial 43, [28], ⟨134, false, (79941/100000)⟩⟩, ⟨.polynomial 44, [37], ⟨135, false, (215133/250000)⟩⟩]
def state94 : List Endpoint := [⟨135, false, (215133/250000)⟩, ⟨134, false, (79941/100000)⟩, ⟨13, true, (159697/500000)⟩, ⟨245, false, (232499/500000)⟩, ⟨578, true, (376519/1000000)⟩, ⟨136, true, (168263/500000)⟩, ⟨135, true, (31489/40000)⟩, ⟨347, true, (373651/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 44, [6], ⟨345, false, (8511/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [53, 65, 30, 38, 20, 42, 41], ⟨357, true, (21063/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [54, 66, 31, 39, 28, 48, 61], ⟨367, true, (152561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [55, 67, 32, 40, 15, 68, 48], ⟨567, true, (156789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [55, 65, 16, 30, 6, 4], ⟨136, false, (400373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,1, false⟩, [56, 66, 17, 31, 18, 11], ⟨156, true, (170159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [57, 4, 73, 42, 27, 5], ⟨347, false, (468331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 38, 31, 19, 76, 48, 73], ⟨236, true, (32827/200000)⟩⟩]
def state95 : List Endpoint := [⟨236, true, (32827/200000)⟩, ⟨347, false, (468331/1000000)⟩, ⟨156, true, (170159/500000)⟩, ⟨136, false, (400373/1000000)⟩, ⟨567, true, (156789/1000000)⟩, ⟨367, true, (152561/1000000)⟩, ⟨357, true, (21063/50000)⟩, ⟨345, false, (8511/40000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 12, 41, 75, 77, 49, 74], ⟨237, true, (21163/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [2, 65, 6, 36, 2], ⟨346, false, (22277/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [3, 66, 7, 37, 50, 67, 52], ⟨569, true, (163447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 5, 16, 72, 30, 13], ⟨36, true, (350609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [30, 8, 9, 73, 74, 70, 51], ⟨468, true, (136897/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [8, 67, 10, 73, 53, 68, 2], ⟨579, true, (168161/1000000)⟩⟩]
def state96 : List Endpoint := [⟨579, true, (168161/1000000)⟩, ⟨468, true, (136897/1000000)⟩, ⟨36, true, (350609/1000000)⟩, ⟨569, true, (163447/1000000)⟩, ⟨346, false, (22277/100000)⟩, ⟨237, true, (21163/125000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-224613/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-571399/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-808279/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-82323/125000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-159697/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-11847/25000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-728049/1000000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[0]), ((-24019/50000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-69571/200000),[])]
def factor10 : Polynomial := [((-267501/500000),[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-64441/100000),[])]
def factor12 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-402447/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [((-31489/40000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor15 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor16 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((79941/100000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-34613/100000),[])]
def factor18 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-31489/40000),[])]
def factor19 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((79941/100000),[])]
def factor20 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor21 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-32827/200000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-136897/1000000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-163447/1000000),[])]
def factor25 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-367371/1000000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-168263/500000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((22277/100000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-170159/500000),[])]
def factor29 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-21163/125000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-40279/125000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-168161/1000000),[])]
def factor32 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-90421/500000),[])]
def factor33 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-373651/1000000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-276801/1000000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93529/1000000),[])]
def factor36 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-30581/125000),[])]
def factor37 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-131213/500000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-341177/1000000),[])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-350609/1000000),[])]
def factor42 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-59571/200000),[])]
def factor43 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-76553/500000),[])]
def factor44 : Polynomial := [(1,[5]),(-1,[3])]
def factor45 : Polynomial := [(1,[2]),(-1,[4])]
def factor46 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation52
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation52
def factor52 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor53 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor54 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-510239/1000000),[])]
def factor55 : Polynomial := [((613641/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor56 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor57 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-2539/12500),[])]
def factor58 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-213443/1000000),[])]
def factor59 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor60 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]
def factor61 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor62 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor63 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
namespace CoordinateRelation64
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(2,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation64
def factor64 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[1, 9]), (-1,[1, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (224613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((224613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (571399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((571399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (808279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((808279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (82323/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((82323/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (159697/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((159697/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (11847/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((11847/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (728049/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((728049/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (24019/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((24019/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (69571/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((69571/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, false, (232499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,5)) ≤ (((232499/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (64441/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((64441/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (402447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((402447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (8511/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((8511/40000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (79941/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((79941/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (34613/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((34613/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (31489/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((31489/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (20059/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((20059/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (32827/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((32827/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (136897/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((136897/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (163447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((163447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (367371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((367371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (168263/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((168263/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (22277/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((22277/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (170159/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((170159/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (21163/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((21163/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (40279/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((40279/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (168161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((168161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (90421/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((90421/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (373651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((373651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (276801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((276801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (30581/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((30581/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (131213/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((131213/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (341177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((341177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (350609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((350609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (59571/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((59571/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (76553/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((76553/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation52.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation52.rel.index facts true).getD [] = (CoordinateRelation52.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation52.rel.terms) hs (by decide +kernel) hr
    unfold factor52
    norm_num [CoordinateRelation52.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (510239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((510239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (386359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((386359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (2539/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((2539/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor57
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (213443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((213443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor58
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor59
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor60
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor61
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor62
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor63
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation64.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (2,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation64.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation64.terms) hs (by decide +kernel) hr
    unfold factor64
    norm_num [CoordinateRelation64.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((229201/1000000),(7541/25000)), ((103819/250000),(243977/500000)), ((79421/100000),(409161/500000)), ((137151/200000),(148209/200000)), ((38613/50000),(409161/500000)), ((356007/500000),(395251/500000)), ((340283/500000),(361869/500000)), ((95059/200000),(526041/1000000)), ((339513/1000000),(190101/500000)), ((244129/500000),(131263/250000)), ((981121/1000000),1), ((7161/31250),(36141/125000)), ((74881/200000),(489679/1000000)), ((188037/200000),1)]

def box0 : Box := [((31/251),(102419/200000)), ((289591/1000000),(31657/55000)), ((361049/500000),(220/251)), ((119477/200000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((370523/1000000),(220/251)), ((66599/500000),(370419/500000)), ((31/251),(629483/1000000)), ((265519/1000000),(150001/200000)), ((169413/250000),1), ((31/251),(80523/200000)), ((31/251),(31657/55000)), ((158757/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(289591/1000000)⟩, ⟨0,13,true,(97559/125000)⟩, ⟨1,3,true,(573261/1000000)⟩, ⟨2,2,true,(361049/500000)⟩, ⟨3,13,true,(158757/200000)⟩, ⟨4,0,false,(102419/200000)⟩, ⟨5,3,true,(119477/200000)⟩, ⟨5,11,false,(80523/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(79223/200000)), ((289591/1000000),(1652/3125)), ((361049/500000),(220/251)), ((119477/200000),(220/251)), ((660723/1000000),(220/251)), ((120777/200000),(220/251)), ((370523/1000000),(220/251)), ((66599/500000),(370419/500000)), ((31/251),(629483/1000000)), ((265519/1000000),(150001/200000)), ((158823/200000),1), ((79229/500000),(80523/200000)), ((319671/1000000),(31657/55000)), ((158757/200000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(158823/200000)⟩, ⟨7,0,false,(79223/200000)⟩, ⟨7,5,true,(120777/200000)⟩, ⟨8,11,true,(79229/500000)⟩, ⟨9,1,false,(1652/3125)⟩, ⟨10,4,true,(267949/500000)⟩, ⟨11,4,true,(660723/1000000)⟩, ⟨12,12,true,(319671/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(79223/200000)), ((289591/1000000),(1652/3125)), ((361049/500000),(870481/1000000)), ((311883/500000),(870773/1000000)), ((732613/1000000),(220/251)), ((120777/200000),(220/251)), ((370523/1000000),(220/251)), ((66599/500000),(370419/500000)), ((31/251),(629483/1000000)), ((265519/1000000),(150001/200000)), ((878443/1000000),1), ((79229/500000),(80523/200000)), ((319671/1000000),(106073/200000)), ((158757/200000),1)]
def cutGroup2 : List Cut := [⟨13,2,false,(870481/1000000)⟩, ⟨13,10,true,(878443/1000000)⟩, ⟨14,4,true,(731113/1000000)⟩, ⟨15,3,true,(311883/500000)⟩, ⟨16,3,false,(874659/1000000)⟩, ⟨17,12,false,(106073/200000)⟩, ⟨18,4,true,(732613/1000000)⟩, ⟨19,3,false,(870773/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(378211/1000000)), ((289591/1000000),(1652/3125)), ((361049/500000),(870481/1000000)), ((627393/1000000),(870773/1000000)), ((732613/1000000),(220/251)), ((120777/200000),(416491/500000)), ((258903/500000),(403907/500000)), ((282557/1000000),(353233/500000)), ((31/251),(629483/1000000)), ((265519/1000000),(150001/200000)), ((878443/1000000),1), ((79229/500000),(80523/200000)), ((319671/1000000),(106073/200000)), ((427229/500000),1)]
def cutGroup3 : List Cut := [⟨20,3,true,(627393/1000000)⟩, ⟨21,5,false,(416491/500000)⟩, ⟨21,13,true,(427229/500000)⟩, ⟨22,7,true,(282557/1000000)⟩, ⟨23,6,false,(403907/500000)⟩, ⟨24,7,false,(353233/500000)⟩, ⟨25,0,false,(378211/1000000)⟩, ⟨25,6,true,(258903/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(378211/1000000)), ((289591/1000000),(1652/3125)), ((361049/500000),(870481/1000000)), ((627393/1000000),(870773/1000000)), ((732613/1000000),(220/251)), ((120777/200000),(416491/500000)), ((264829/500000),(403907/500000)), ((9179/25000),(598641/1000000)), ((50979/200000),(1363/2500)), ((4554/15625),(349/500)), ((878443/1000000),1), ((79229/500000),(80523/200000)), ((319671/1000000),(106073/200000)), ((427229/500000),1)]
def cutGroup4 : List Cut := [⟨26,7,true,(9179/25000)⟩, ⟨27,6,true,(264829/500000)⟩, ⟨28,7,false,(598641/1000000)⟩, ⟨29,9,true,(4554/15625)⟩, ⟨30,8,false,(136907/250000)⟩, ⟨31,9,false,(349/500)⟩, ⟨32,8,true,(50979/200000)⟩, ⟨33,8,false,(1363/2500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(378211/1000000)), ((289591/1000000),(1652/3125)), ((361049/500000),(870481/1000000)), ((627393/1000000),(870773/1000000)), ((732613/1000000),(220/251)), ((120777/200000),(416491/500000)), ((69833/125000),(781081/1000000)), ((20773/50000),(598641/1000000)), ((50979/200000),(54589/125000)), ((394841/1000000),(621067/1000000)), ((878443/1000000),1), ((79229/500000),(80523/200000)), ((319671/1000000),(106073/200000)), ((427229/500000),1)]
def cutGroup5 : List Cut := [⟨34,9,false,(621067/1000000)⟩, ⟨35,9,true,(39521/125000)⟩, ⟨36,7,true,(193333/500000)⟩, ⟨37,9,true,(394841/1000000)⟩, ⟨38,6,true,(69833/125000)⟩, ⟨39,8,false,(54589/125000)⟩, ⟨40,6,false,(781081/1000000)⟩, ⟨41,7,true,(20773/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((160099/1000000),(378211/1000000)), ((289591/1000000),(1652/3125)), ((732613/1000000),(870481/1000000)), ((627393/1000000),(416491/500000)), ((732613/1000000),(870481/1000000)), ((627393/1000000),(416491/500000)), ((69833/125000),(781081/1000000)), ((20773/50000),(598641/1000000)), ((259347/1000000),(54589/125000)), ((403717/1000000),(621067/1000000)), ((878443/1000000),1), ((160099/1000000),(80523/200000)), ((319671/1000000),(106073/200000)), ((427229/500000),1)]
def cutGroup6 : List Cut := [⟨42,9,true,(403717/1000000)⟩, ⟨43,8,true,(259347/1000000)⟩, ⟨44,3,false,(416491/500000)⟩, ⟨44,5,true,(627393/1000000)⟩, ⟨45,2,true,(732613/1000000)⟩, ⟨45,4,false,(870481/1000000)⟩, ⟨46,0,true,(160099/1000000)⟩, ⟨47,11,true,(160099/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((162531/1000000),(378211/1000000)), ((6248/15625),(1652/3125)), ((732613/1000000),(861789/1000000)), ((627393/1000000),(828451/1000000)), ((732613/1000000),(861789/1000000)), ((627393/1000000),(828451/1000000)), ((69833/125000),(781081/1000000)), ((20773/50000),(291697/500000)), ((259347/1000000),(54589/125000)), ((403717/1000000),(621067/1000000)), ((878443/1000000),1), ((160099/1000000),(80523/200000)), ((319671/1000000),(106073/200000)), ((427229/500000),1)]
def cutGroup7 : List Cut := [⟨48,2,false,(861789/1000000)⟩, ⟨49,4,false,(861789/1000000)⟩, ⟨50,3,false,(828451/1000000)⟩, ⟨51,5,false,(828451/1000000)⟩, ⟨52,7,false,(291697/500000)⟩, ⟨53,0,true,(162531/1000000)⟩, ⟨54,1,true,(74101/250000)⟩, ⟨0,1,true,(6248/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((162531/1000000),(348071/1000000)), ((6248/15625),(1652/3125)), ((77573/100000),(861789/1000000)), ((633979/1000000),(389143/500000)), ((732613/1000000),(861789/1000000)), ((642911/1000000),(828451/1000000)), ((69833/125000),(781081/1000000)), ((20773/50000),(291697/500000)), ((259347/1000000),(54589/125000)), ((403717/1000000),(621067/1000000)), ((878443/1000000),1), ((100667/500000),(311887/1000000)), ((319671/1000000),(106073/200000)), ((427229/500000),1)]
def cutGroup8 : List Cut := [⟨2,2,true,(77573/100000)⟩, ⟨5,3,true,(633979/1000000)⟩, ⟨5,11,false,(354571/1000000)⟩, ⟨6,11,false,(311887/1000000)⟩, ⟨55,3,false,(389143/500000)⟩, ⟨7,0,false,(348071/1000000)⟩, ⟨7,5,true,(642911/1000000)⟩, ⟨8,11,true,(100667/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((162531/1000000),(348071/1000000)), ((6248/15625),(256967/500000)), ((77573/100000),(838809/1000000)), ((655129/1000000),(389143/500000)), ((758573/1000000),(861789/1000000)), ((642911/1000000),(828451/1000000)), ((69833/125000),(781081/1000000)), ((20773/50000),(291697/500000)), ((259347/1000000),(54589/125000)), ((403717/1000000),(621067/1000000)), ((953239/1000000),1), ((100667/500000),(311887/1000000)), ((85131/250000),(515659/1000000)), ((427229/500000),1)]
def cutGroup9 : List Cut := [⟨9,1,false,(256967/500000)⟩, ⟨12,12,true,(85131/250000)⟩, ⟨13,2,false,(838809/1000000)⟩, ⟨13,10,true,(953239/1000000)⟩, ⟨14,4,true,(757443/1000000)⟩, ⟨15,3,true,(655129/1000000)⟩, ⟨17,12,false,(515659/1000000)⟩, ⟨18,4,true,(758573/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((162531/1000000),(338201/1000000)), ((6248/15625),(256967/500000)), ((77573/100000),(838809/1000000)), ((655129/1000000),(389143/500000)), ((758573/1000000),(428389/500000)), ((644187/1000000),(819857/1000000)), ((595611/1000000),(190681/250000)), ((20773/50000),(291697/500000)), ((259347/1000000),(54589/125000)), ((403717/1000000),(621067/1000000)), ((953239/1000000),1), ((100667/500000),(311887/1000000)), ((85131/250000),(515659/1000000)), ((893381/1000000),1)]
def cutGroup10 : List Cut := [⟨56,4,false,(428389/500000)⟩, ⟨21,5,false,(819857/1000000)⟩, ⟨21,13,true,(893381/1000000)⟩, ⟨23,6,false,(190681/250000)⟩, ⟨25,0,false,(338201/1000000)⟩, ⟨25,5,true,(644187/1000000)⟩, ⟨25,6,true,(558887/1000000)⟩, ⟨26,6,true,(595611/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((162531/1000000),(338201/1000000)), ((6248/15625),(256967/500000)), ((77573/100000),(838809/1000000)), ((655129/1000000),(389143/500000)), ((758573/1000000),(428389/500000)), ((644187/1000000),(819857/1000000)), ((637507/1000000),(190681/250000)), ((222309/500000),(290827/500000)), ((275117/1000000),(54589/125000)), ((27227/62500),(588607/1000000)), ((953239/1000000),1), ((100667/500000),(311887/1000000)), ((85131/250000),(515659/1000000)), ((893381/1000000),1)]
def cutGroup11 : List Cut := [⟨26,7,true,(222309/500000)⟩, ⟨28,7,false,(291509/500000)⟩, ⟨57,9,true,(419647/1000000)⟩, ⟨32,8,true,(275117/1000000)⟩, ⟨34,9,false,(588607/1000000)⟩, ⟨58,7,false,(290827/500000)⟩, ⟨37,9,true,(27227/62500)⟩, ⟨38,6,true,(637507/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((162531/1000000),(338201/1000000)), ((6248/15625),(256967/500000)), ((77573/100000),(838809/1000000)), ((655129/1000000),(389143/500000)), ((758573/1000000),(838809/1000000)), ((655129/1000000),(819857/1000000)), ((163089/250000),(755779/1000000)), ((222309/500000),(277411/500000)), ((176/625),(8439/20000)), ((87173/200000),(588607/1000000)), ((953239/1000000),1), ((100667/500000),(311887/1000000)), ((85131/250000),(515659/1000000)), ((893381/1000000),1)]
def cutGroup12 : List Cut := [⟨38,7,false,(277411/500000)⟩, ⟨59,6,true,(163089/250000)⟩, ⟨39,8,false,(8439/20000)⟩, ⟨40,6,false,(755779/1000000)⟩, ⟨42,9,true,(87173/200000)⟩, ⟨43,8,true,(176/625)⟩, ⟨44,5,true,(655129/1000000)⟩, ⟨45,4,false,(838809/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((213333/1000000),(338201/1000000)), ((103819/250000),(256967/500000)), ((77573/100000),(835809/1000000)), ((655129/1000000),(389143/500000)), ((758573/1000000),(835809/1000000)), ((655129/1000000),(81223/100000)), ((163089/250000),(755779/1000000)), ((222309/500000),(110023/200000)), ((176/625),(8439/20000)), ((87173/200000),(588607/1000000)), ((953239/1000000),1), ((339/1600),(311887/1000000)), ((85131/250000),(515659/1000000)), ((893381/1000000),1)]
def cutGroup13 : List Cut := [⟨46,0,true,(339/1600)⟩, ⟨47,11,true,(339/1600)⟩, ⟨48,2,false,(835809/1000000)⟩, ⟨49,4,false,(835809/1000000)⟩, ⟨51,5,false,(81223/100000)⟩, ⟨52,7,false,(110023/200000)⟩, ⟨53,0,true,(213333/1000000)⟩, ⟨0,1,true,(103819/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((213333/1000000),(6637/20000)), ((103819/250000),(256967/500000)), ((79421/100000),(835809/1000000)), ((137151/200000),(148209/200000)), ((758573/1000000),(835809/1000000)), ((693713/1000000),(81223/100000)), ((163089/250000),(755779/1000000)), ((222309/500000),(110023/200000)), ((176/625),(8439/20000)), ((87173/200000),(588607/1000000)), ((953239/1000000),1), ((221147/1000000),(18163/62500)), ((85131/250000),(515659/1000000)), ((893381/1000000),1)]
def cutGroup14 : List Cut := [⟨2,2,true,(79421/100000)⟩, ⟨5,3,true,(137151/200000)⟩, ⟨5,11,false,(152203/500000)⟩, ⟨6,11,false,(18163/62500)⟩, ⟨55,3,false,(148209/200000)⟩, ⟨7,0,false,(6637/20000)⟩, ⟨7,5,true,(693713/1000000)⟩, ⟨8,11,true,(221147/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((213333/1000000),(6637/20000)), ((103819/250000),(243977/500000)), ((79421/100000),(821119/1000000)), ((137151/200000),(148209/200000)), ((38613/50000),(835809/1000000)), ((693713/1000000),(81223/100000)), ((163089/250000),(755779/1000000)), ((222309/500000),(110023/200000)), ((176/625),(8439/20000)), ((87173/200000),(588607/1000000)), ((981121/1000000),1), ((221147/1000000),(36141/125000)), ((182347/500000),(489679/1000000)), ((893381/1000000),1)]
def cutGroup15 : List Cut := [⟨9,1,false,(243977/500000)⟩, ⟨12,12,true,(182347/500000)⟩, ⟨13,2,false,(821119/1000000)⟩, ⟨13,10,true,(981121/1000000)⟩, ⟨13,11,false,(36141/125000)⟩, ⟨14,4,true,(771693/1000000)⟩, ⟨17,12,false,(489679/1000000)⟩, ⟨18,4,true,(38613/50000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def box16 : Box := [((213333/1000000),(12067/40000)), ((103819/250000),(243977/500000)), ((79421/100000),(821119/1000000)), ((137151/200000),(148209/200000)), ((38613/50000),(830523/1000000)), ((356007/500000),(200089/250000)), ((163307/250000),(147337/200000)), ((95059/200000),(110023/200000)), ((176/625),(8439/20000)), ((87173/200000),(588607/1000000)), ((981121/1000000),1), ((221147/1000000),(36141/125000)), ((182347/500000),(489679/1000000)), ((188037/200000),1)]
def cutGroup16 : List Cut := [⟨56,4,false,(830523/1000000)⟩, ⟨21,5,false,(200089/250000)⟩, ⟨21,13,true,(188037/200000)⟩, ⟨23,6,false,(147337/200000)⟩, ⟨25,0,false,(12067/40000)⟩, ⟨25,5,true,(356007/500000)⟩, ⟨26,6,true,(163307/250000)⟩, ⟨26,7,true,(95059/200000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some box16 := by
  decide +kernel

def box17 : Box := [((213333/1000000),(12067/40000)), ((103819/250000),(243977/500000)), ((79421/100000),(821119/1000000)), ((137151/200000),(148209/200000)), ((38613/50000),(830523/1000000)), ((356007/500000),(200089/250000)), ((340283/500000),(147337/200000)), ((95059/200000),(526041/1000000)), ((154033/500000),(190101/500000)), ((244129/500000),(279233/500000)), ((981121/1000000),1), ((221147/1000000),(36141/125000)), ((182347/500000),(489679/1000000)), ((188037/200000),1)]
def cutGroup17 : List Cut := [⟨57,9,true,(3561/8000)⟩, ⟨30,8,false,(190101/500000)⟩, ⟨32,8,true,(154033/500000)⟩, ⟨60,9,true,(244129/500000)⟩, ⟨34,9,false,(279233/500000)⟩, ⟨61,7,false,(537159/1000000)⟩, ⟨38,6,true,(340283/500000)⟩, ⟨38,7,false,(526041/1000000)⟩]
theorem cutCheck17 : refineBox coordinateFactors box16 cutGroup17 = some box17 := by
  decide +kernel

def box18 : Box := [((229201/1000000),(7541/25000)), ((103819/250000),(243977/500000)), ((79421/100000),(821119/1000000)), ((137151/200000),(148209/200000)), ((38613/50000),(821119/1000000)), ((356007/500000),(200089/250000)), ((340283/500000),(366533/500000)), ((95059/200000),(526041/1000000)), ((339513/1000000),(190101/500000)), ((244129/500000),(131263/250000)), ((981121/1000000),1), ((7161/31250),(36141/125000)), ((74881/200000),(489679/1000000)), ((188037/200000),1)]
def cutGroup18 : List Cut := [⟨62,0,true,(229201/1000000)⟩, ⟨62,8,true,(339513/1000000)⟩, ⟨62,9,false,(131263/250000)⟩, ⟨63,0,false,(7541/25000)⟩, ⟨39,12,true,(74881/200000)⟩, ⟨40,6,false,(366533/500000)⟩, ⟨45,4,false,(821119/1000000)⟩, ⟨47,11,true,(7161/31250)⟩]
theorem cutCheck18 : refineBox coordinateFactors box17 cutGroup18 = some box18 := by
  decide +kernel

def cutGroup19 : List Cut := [⟨48,2,false,(409161/500000)⟩, ⟨49,4,false,(409161/500000)⟩, ⟨51,5,false,(395251/500000)⟩, ⟨64,6,false,(361869/500000)⟩]
theorem cutCheck19 : refineBox coordinateFactors box18 cutGroup19 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  have hbox := refineBox_sound hbox hf cutCheck16
  have hbox := refineBox_sound hbox hf cutCheck17
  have hbox := refineBox_sound hbox hf cutCheck18
  have hbox := refineBox_sound hbox hf cutCheck19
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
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
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  exact coordinate_bounds p hbox hs hstate96


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-34320446579/100000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2506245831/10000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-324687559191/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-96516288963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-154774170831/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-13085893367/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-184532268499/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-483618147/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-166228052913/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-36036698499/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-26548431939/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2012415543/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-3689274937/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((-8441232831/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-75897374427/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-233652337473/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-133484481883/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-94475292201/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((-6502774421/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,7,8) true) := by
    apply Bracket.fact_intro (1,7,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 false
            [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10])] ((76376861/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-576100023/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-247745974927/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨138, false, (19615287773/50000000000)⟩, ⟨135, false, (409161/500000)⟩, ⟨348, false, (10534246047/100000000000)⟩, ⟨134, false, (75122275603/100000000000)⟩, ⟨17, false, (106703881401/500000000000)⟩, ⟨14, false, (561301/1000000)⟩, ⟨45, false, (10455515199/25000000000)⟩, ⟨34, false, (66121477841/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨468, true, (52799846967/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (88489137841/500000000000)⟩, ⟨378, true, (89941994191/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (2012415543/5000000000)⟩, ⟨135, true, (7768584811/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (19219333493/50000000000)⟩, ⟨345, true, (90839/500000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (393794501/500000000)⟩, ⟨34, true, (29590037617/50000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (19615287773/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((19615287773/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (409161/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((409161/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (10534246047/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((10534246047/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (75122275603/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((75122275603/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (106703881401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((106703881401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (561301/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((561301/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (10455515199/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((10455515199/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (66121477841/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((66121477841/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,8) true (52799846967/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 false
              [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10])] ((-52799846967/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,7) true (88489137841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
              [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-88489137841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,7,8) false (89941994191/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-89941994191/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (2012415543/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2012415543/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (7768584811/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-7768584811/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (19219333493/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-19219333493/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (90839/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-90839/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (393794501/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-393794501/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (29590037617/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-29590037617/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(1,[13, 378]), (-1,[37, 138]), (1,[38, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(1,[135, 378]), (-1,[357, 138]), (-1,[358, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (1,[17, 138]), (-1,[18, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (-1,[17, 148]), (1,[18, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 13, 9], ⟨138, true, (365883/1000000)⟩⟩, ⟨.polynomial 0, [1, 14, 10], ⟨137, false, (59711/500000)⟩⟩, ⟨.polynomial 0, [2, 16, 11], ⟨378, false, (103153/500000)⟩⟩, ⟨.polynomial 1, [14, 13, 11], ⟨478, true, (291599/1000000)⟩⟩, ⟨.polynomial 2, [27, 24, 26, 25, 10], ⟨37, true, (61347/200000)⟩⟩, ⟨.polynomial 3, [12, 2, 0, 22, 23], ⟨38, false, (8771/31250)⟩⟩, ⟨.polynomial 4, [1, 5, 0, 4, 3], ⟨13, true, (95381/250000)⟩⟩, ⟨.polynomial 5, [26, 6, 24, 23, 10], ⟨358, true, (184659/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (184659/1000000)⟩, ⟨13, true, (95381/250000)⟩, ⟨38, false, (8771/31250)⟩, ⟨37, true, (61347/200000)⟩, ⟨478, true, (291599/1000000)⟩, ⟨378, false, (103153/500000)⟩, ⟨137, false, (59711/500000)⟩, ⟨138, true, (365883/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [26, 7, 25, 22, 5], ⟨134, true, (723631/1000000)⟩⟩, ⟨.polynomial 6, [12, 6, 26, 23, 8], ⟨347, false, (79989/200000)⟩⟩, ⟨.polynomial 7, [11, 7, 2, 24, 25], ⟨138, false, (37679/100000)⟩⟩, ⟨.polynomial 8, [34, 23, 32, 2, 1], ⟨14, true, (430143/1000000)⟩⟩, ⟨.polynomial 8, [17, 2, 33, 3, 35], ⟨147, false, (265617/1000000)⟩⟩, ⟨.polynomial 9, [4, 9, 15, 0, 3], ⟨148, true, (114409/250000)⟩⟩, ⟨.polynomial 10, [7, 0, 2, 13, 17], ⟨18, true, (441921/1000000)⟩⟩, ⟨.polynomial 11, [8, 24, 0, 29, 4], ⟨17, true, (50811/250000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (50811/250000)⟩, ⟨18, true, (441921/1000000)⟩, ⟨148, true, (114409/250000)⟩, ⟨147, false, (265617/1000000)⟩, ⟨14, true, (430143/1000000)⟩, ⟨138, false, (37679/100000)⟩, ⟨347, false, (79989/200000)⟩, ⟨134, true, (723631/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 11, [20, 5, 9, 25, 30], ⟨18, false, (483099/1000000)⟩⟩, ⟨.polynomial 12, [5, 26, 1, 3, 4], ⟨18, true, (500777/1000000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (500777/1000000)⟩, ⟨18, false, (483099/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  exact false_of_endpoints (index := areaIndex (0,1,8))
    (l := 0) (u := 1) (low := (500777/1000000)) (high := (483099/1000000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmmp
